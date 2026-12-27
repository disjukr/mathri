/-
The bracket `q` of the table entry of the exponential of the binary64 powers, in any rounding mode:
`(1 + Tt)·2^τ - 1` within `15·2^-53·|tl| + 0.9·2^-60` (`kq_spec`).
-/
module

public import Mathri.Pow.F64.AnyMode.Fn
public import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.CR.FastPoly
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (InL fE fE_spec LN_spec fsExp fsT fsTt fsT_spec or_zero ite_zero fs_lt wLN
    wE2 wE3
  wE4 wE5 w1)
open Mathri.Exp2 (tabW)

set_option exponentiation.threshold 2000

/-! ## Roundings -/

theorem rnd (md : Mode) (z : ℝ) :
    |Model.roundAt fmt z md - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200 := by
  refine (roundAtM_err md z).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [u]; norm_num
  · rw [η]; norm_num

theorem fmaE (md : Mode) {a b c : Binary64} {A B C : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (fc : Fin64 c) (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (h : A * B + C ≤
        2 ^ 100) :
    Fin64 (ExecFloat.Binary.fma a b c md) ∧
      |val (ExecFloat.Binary.fma a b c md) - (val a * val b + val c)| ≤
        1 / 4503599627370496 * |val a * val b + val c| + 1 / 2 ^ 200 := by
  have m := pm hA hB
  have big : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ) :=
    (abs_add_le _ _).trans ((add_le_add m hC).trans (h.trans (by norm_num)))
  obtain ⟨f, v⟩ := fmaM_val md fa fb fc big
  exact ⟨f, by rw [v]; exact rnd md _⟩

private theorem abs_sum12 (a b c d e f g h i j k l : ℝ) :
    |a + b + c + d + e + f + g + h + i + j + k + l| ≤
      |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| + |i| + |j| + |k| + |l| := by
  iterate 11 refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact le_rfl

/-! ## The bracket -/

/-- `q` of the kernel, from `rr`, `tl` and `Tt`. -/
noncomputable def kq (md : Mode) (rr tl Tt : Binary64) : Binary64 :=
  let re := ExecFloat.Binary.add rr tl md
  let e2 := ExecFloat.Binary.mul re re md
  ExecFloat.Binary.fma rr (d64 wLN)
    (ExecFloat.Binary.fma e2
      (ExecFloat.Binary.fma e2 (ExecFloat.Binary.fma re (d64 wE5) (d64 wE4) md)
        (ExecFloat.Binary.fma re (d64 wE3) (d64 wE2) md) md)
      (ExecFloat.Binary.fma Tt (ExecFloat.Binary.fma rr (d64 wLN) (d64 w1) md)
        (ExecFloat.Binary.mul tl (d64 wLN) md) md) md) md

private theorem con (w : ℕ) (q : ℚ) (h : decodes w q = true) : Fin64 (d64 w) ∧ val (d64 w) = q :=
  of_decodes h

/-- `r² fE r` at two nearby points. -/
private theorem lipE {re τ tl : ℝ} (reb : |re| ≤ 2 / 1000) (τb : |τ| ≤ 1 / 500)
    (δ : |re - τ| ≤ 1 / 2 ^ 57 + 14 / 2 ^ 53 * |tl|) :
    |re * re * fE re - τ * τ * fE τ| ≤ 1 / 2 ^ 65 + 1 / 16 / 2 ^ 53 * |tl| := by
  have t0 := abs_nonneg tl
  set k := 2163768014451041 / 9007199254740992 * (re + τ) +
    7998985059213499 / 144115188075855872 * (re * re + re * τ + τ * τ) +
    5544474293546773 / 576460752303423488 * ((re + τ) * (re * re + τ * τ)) +
    6149018647146691 / 4611686018427387904 *
      (re * re * re * re + re * re * re * τ + re * re * τ * τ + re * τ * τ * τ +
          τ * τ * τ * τ) with hk
  have id : re * re * fE re - τ * τ * fE τ = (re - τ) * k := by rw [hk]; unfold fE; ring
  have τb' : |τ| ≤ 2 / 1000 := τb.trans (by norm_num)
  have kb : |k| ≤ 2 / 1000 := by
    have h1 : |re| ^ 1 ≤ 2 / 1000 := by rw [pow_one]; exact reb
    have r2 := abs_le.1 reb
    have s2 := abs_le.1 τb'
    have m1 := abs_le.1 ((pm reb reb).trans_eq (by norm_num : (2 / 1000 : ℝ) * (2 / 1000) =
        4 / 1000000))
    have m2 := abs_le.1 ((pm reb τb').trans_eq (by norm_num : (2 / 1000 : ℝ) * (2 / 1000) =
        4 / 1000000))
    have m3 := abs_le.1 ((pm τb' τb').trans_eq (by norm_num : (2 / 1000 : ℝ) * (2 / 1000) =
        4 / 1000000))
    have t1 : |re + τ| ≤ 4 / 1000 := (abs_add_le _ _).trans (by linarith only [reb, τb'])
    have t2 : |re * re + re * τ + τ * τ| ≤ 12 / 1000000 := by
      rw [abs_le]
      exact ⟨by linarith only [m1.1, m2.1, m3.1], by linarith only [m1.2, m2.2, m3.2]⟩
    have t3 : |(re + τ) * (re * re + τ * τ)| ≤ 1 / 1000000 := by
      refine (pm t1 (B := 8 / 1000000) ?_).trans (by norm_num)
      rw [abs_le]; exact ⟨by linarith only [m1.1, m3.1], by linarith only [m1.2, m3.2]⟩
    have q : ∀ a b : ℝ, |a| ≤ 4 / 1000000 → |b| ≤ 4 / 1000000 → |a * b| ≤ 1 / 1000000000 :=
      fun a b ha hb => (pm ha hb).trans (by norm_num)
    have n1 := abs_le.2 ⟨m1.1, m1.2⟩
    have n2 := abs_le.2 ⟨m2.1, m2.2⟩
    have n3 := abs_le.2 ⟨m3.1, m3.2⟩
    have t4 : |re * re * re * re + re * re * re * τ + re * re * τ * τ + re * τ * τ * τ +
        τ * τ * τ * τ| ≤
        5 / 1000000000 := by
      have u1 := abs_le.1 (q _ _ n1 n1)
      have u2 := abs_le.1 (q _ _ n1 n2)
      have u3 := abs_le.1 (q _ _ n1 n3)
      have u4 := abs_le.1 (q _ _ n2 n3)
      have u5 := abs_le.1 (q _ _ n3 n3)
      have e : re * re * re * re + re * re * re * τ + re * re * τ * τ + re * τ * τ * τ +
          τ * τ * τ * τ =
          (re * re) * (re * re) + (re * re) * (re * τ) + (re * re) * (τ * τ) +
              (re * τ) * (τ * τ) +
            (τ * τ) * (τ * τ) := by ring
      rw [e, abs_le]
      exact ⟨by linarith only [u1.1, u2.1, u3.1, u4.1, u5.1], by linarith only [u1.2, u2.2, u3.2,
          u4.2, u5.2]⟩
    have p : ∀ (c v V : ℝ), 0 ≤ c → |v| ≤ V → |c * v| ≤ c * V := fun c v V hc hv => by
      rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hv hc
    rw [hk]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (p _ _ _ (by norm_num) t1) (p _ _ _ (by
        norm_num) t2))
      (p _ _ _ (by norm_num) t3)) (p _ _ _ (by norm_num) t4)).trans (by norm_num)
  rw [id]
  exact (pm δ kb).trans (by linarith only [t0])

/-- `q` against `(1 + Tt)·2^τ - 1`. -/
private theorem real {d tl rr re e2 qe r54 r32 g o X M q c Tt τ : ℝ}
    (hd : |rr - d| ≤ 1 / 4503599627370496 * |d| + 1 / 2 ^ 200) (hρ : |d + tl| ≤ 1998 / 1000000)
    (ht : |tl| ≤ 1 / 64) (hT : |Tt| ≤ 1 / 2 ^ 53)
    (hτ : |τ - (d + tl)| ≤ 12 / 2 ^ 53 * |tl| + 1 / 2 ^ 67)
    (hc : |c - Real.log 2| ≤ 84 / 100 / 2 ^ 55)
    (hre : |re - (rr + tl)| ≤ 1 / 4503599627370496 * |rr + tl| + 1 / 2 ^ 200)
    (he2 : |e2 - re * re| ≤ 1 / 4503599627370496 * |re * re| + 1 / 2 ^ 200)
    (h54 : |r54 - (re * (6149018647146691 / 4611686018427387904) + 5544474293546773 /
        576460752303423488)| ≤
      1 / 4503599627370496 * |re * (6149018647146691 / 4611686018427387904) +
        5544474293546773 / 576460752303423488| + 1 / 2 ^ 200)
    (h32 : |r32 - (re * (7998985059213499 / 144115188075855872) + 2163768014451041 /
        9007199254740992)| ≤
      1 / 4503599627370496 * |re * (7998985059213499 / 144115188075855872) +
        2163768014451041 / 9007199254740992| + 1 / 2 ^ 200)
    (hqe : |qe - (e2 * r54 + r32)| ≤ 1 / 4503599627370496 * |e2 * r54 + r32| + 1 / 2 ^ 200)
    (hg : |g - tl * c| ≤ 1 / 4503599627370496 * |tl * c| + 1 / 2 ^ 200)
    (ho : |o - (rr * c + 1)| ≤ 1 / 4503599627370496 * |rr * c + 1| + 1 / 2 ^ 200)
    (hX : |X - (Tt * o + g)| ≤ 1 / 4503599627370496 * |Tt * o + g| + 1 / 2 ^ 200)
    (hM : |M - (e2 * qe + X)| ≤ 1 / 4503599627370496 * |e2 * qe + X| + 1 / 2 ^ 200)
    (hq : |q - (rr * c + M)| ≤ 1 / 4503599627370496 * |rr * c + M| + 1 / 2 ^ 200) :
    |q| ≤ 15 / 10000 ∧
      |q - ((1 + Tt) * (2 : ℝ) ^ τ - 1)| ≤ 15 / 2 ^ 53 * |tl| + 9 / 10 / 2 ^ 60 - 1 / 2 ^ 88 := by
  have t0 := abs_nonneg tl
  have l1 := Mathri.Real.log2_lt
  have l0 := Mathri.Real.log2_gt
  have hLl : |Real.log 2| ≤ 6932 / 10000 := by rw [abs_of_pos (by linarith only [l0])]; exact l1.le
  have hcb : |c| ≤ 6933 / 10000 := by have := abs_le_of_sub hc; linarith only [this, hLl]
  have d1 : |d| ≤ 1998 / 1000000 + |tl| := by
    have := abs_sub (d + tl) tl; rw [add_sub_cancel_right] at this; linarith only [this, hρ]
  have rrd : |rr - d| ≤ 1 / 2 ^ 57 := by linarith only [hd, d1, ht]
  have rrb : |rr| ≤ 1 / 50 := by have := abs_le_of_sub rrd; linarith only [this, d1, ht]
  have rt : |rr + tl| ≤ 1999 / 1000000 := by
    have := abs_add_le (rr - d) (d + tl)
    rw [show rr - d + (d + tl) = rr + tl by ring] at this
    linarith only [this, rrd, hρ]
  have δre : |re - (d + tl)| ≤ 1 / 4503599627370496 * (1999 / 1000000) + 1 / 2 ^ 200 +
      1 / 4503599627370496 * (1998 / 1000000 + |tl|) + 1 / 2 ^ 200 := by
    have := abs_add_le (re - (rr + tl)) (rr - d)
    rw [show re - (rr + tl) + (rr - d) = re - (d + tl) by ring] at this
    linarith only [this, hre, hd, rt, d1]
  have reb : |re| ≤ 2 / 1000 := by
    have := abs_le_of_sub δre; linarith only [this, hρ, ht]
  have τb : |τ| ≤ 1 / 500 := by
    have := abs_le_of_sub hτ; linarith only [this, hρ, ht]
  have re2 : |re * re| ≤ 4 / 1000000 := (pm reb reb).trans (by norm_num)
  have e2e : |e2 - re * re| ≤ 1 / 2 ^ 69 := by linarith only [he2, re2]
  have e2b : |e2| ≤ 401 / 100000000 := by have := abs_le_of_sub e2e; linarith only [this, re2]
  have c54 : |re * (6149018647146691 / 4611686018427387904) + 5544474293546773 / 576460752303423488|
      ≤
      97 / 10000 := by
    have a := pm reb (by rw [abs_of_pos (by norm_num)] :
      |(6149018647146691 / 4611686018427387904 : ℝ)| ≤ 6149018647146691 / 4611686018427387904)
    have b := abs_add_le (re * (6149018647146691 / 4611686018427387904))
      (5544474293546773 / 576460752303423488)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 5544474293546773 / 576460752303423488)] at b
    linarith only [a, b]
  have c32 : |re * (7998985059213499 / 144115188075855872) + 2163768014451041 / 9007199254740992| ≤
      2404 / 10000 := by
    have a := pm reb (by rw [abs_of_pos (by norm_num)] :
      |(7998985059213499 / 144115188075855872 : ℝ)| ≤ 7998985059213499 / 144115188075855872)
    have b := abs_add_le (re * (7998985059213499 / 144115188075855872))
      (2163768014451041 / 9007199254740992)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2163768014451041 / 9007199254740992)] at b
    linarith only [a, b]
  have b54 : |r54| ≤ 98 / 10000 := by have := abs_le_of_sub h54; linarith only [this, c54]
  have b32 : |r32| ≤ 2405 / 10000 := by have := abs_le_of_sub h32; linarith only [this, c32]
  have p54 : |e2 * r54| ≤ 1 / 1000000 := (pm e2b b54).trans (by norm_num)
  have s54 : |e2 * r54 + r32| ≤ 2406 / 10000 := by
    have := abs_add_le (e2 * r54) r32; linarith only [this, p54, b32]
  have qeb : |qe| ≤ 241 / 1000 := by have := abs_le_of_sub hqe; linarith only [this, s54]
  -- `qe` against `fE re`
  have qf : |qe - fE re| ≤ 1 / 2 ^ 52 := by
    have id : qe - fE re = (qe - (e2 * r54 + r32)) + (e2 - re * re) * r54 +
        (re * re) * (r54 - (re * (6149018647146691 / 4611686018427387904) +
          5544474293546773 / 576460752303423488)) +
        (r32 - (re * (7998985059213499 / 144115188075855872) + 2163768014451041 / 9007199254740992))
            := by
      unfold fE; ring
    have a := pm e2e b54
    have h54' : |r54 - (re * (6149018647146691 / 4611686018427387904) +
        5544474293546773 / 576460752303423488)| ≤ 1 / 2 ^ 58 := by linarith only [h54, c54]
    have b := pm re2 h54'
    rw [id]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
    linarith only [hqe, s54, a, b, h32, c32]
  have qeq : |e2 * qe - re * re * fE re| ≤ 1 / 2 ^ 68 := by
    have id : e2 * qe - re * re * fE re = (e2 - re * re) * qe + (re * re) * (qe - fE re) := by ring
    have a := pm e2e qeb
    have b := pm re2 qf
    rw [id]; refine (abs_add_le _ _).trans ?_
    linarith only [a, b]
  -- `r² fE r` at `re` against `τ`
  have δ : |re - τ| ≤ 1 / 2 ^ 57 + 14 / 2 ^ 53 * |tl| := by
    have := abs_sub (re - (d + tl)) (τ - (d + tl))
    rw [show re - (d + tl) - (τ - (d + tl)) = re - τ by ring] at this
    linarith only [this, δre, hτ, t0]
  have lip := lipE reb τb δ
  -- the rest
  have cL : |(d + tl) * (c - Real.log 2)| ≤ 1998 / 1000000 * (84 / 100 / 2 ^ 55) := pm hρ hc
  have tL : |((d + tl) - τ) * Real.log 2| ≤ (12 / 2 ^ 53 * |tl| + 1 / 2 ^ 67) * (6932 / 10000) :=
    pm (by rw [abs_sub_comm]; exact hτ) hLl
  have rc : |(rr - d) * c| ≤ (1 / 4503599627370496 * (1998 / 1000000 + |tl|) + 1 / 2 ^ 200) *
      (6933 / 10000) :=
    pm (hd.trans (by linarith only [d1])) hcb
  have ε := fE_spec τb
  have E2 : |(2 : ℝ) ^ τ - 1 - τ * Real.log 2| ≤ 11 / 10000000 := by
    have τ2 : |τ * τ| ≤ 4 / 1000000 := (pm τb τb).trans (by norm_num)
    have fb : |fE τ| ≤ 241 / 1000 := by
      have a := pm τb (by rw [abs_of_pos (by norm_num)] :
        |(7998985059213499 / 144115188075855872 : ℝ)| ≤ 7998985059213499 / 144115188075855872)
      have b := pm τ2 (by rw [abs_of_pos (by norm_num)] :
        |(5544474293546773 / 576460752303423488 : ℝ)| ≤ 5544474293546773 / 576460752303423488)
      have c' := pm (pm τ2 τb) (by rw [abs_of_pos (by norm_num)] :
        |(6149018647146691 / 4611686018427387904 : ℝ)| ≤ 6149018647146691 / 4611686018427387904)
      have id : fE τ = 2163768014451041 / 9007199254740992 +
          τ * (7998985059213499 / 144115188075855872) +
          τ * τ * (5544474293546773 / 576460752303423488) +
          τ * τ * τ * (6149018647146691 / 4611686018427387904) := by unfold fE; ring
      rw [id]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2163768014451041 / 9007199254740992)]
      linarith only [a, b, c']
    have h := pm τ2 fb
    have t := abs_le_of_sub ε
    rw [abs_sub_comm] at ε
    have s := abs_add_le (τ * Real.log 2) (τ ^ 2 * fE τ)
    have e : τ * τ = τ ^ 2 := by ring
    rw [e] at h
    have id : (2 : ℝ) ^ τ - 1 - τ * Real.log 2 =
        τ ^ 2 * fE τ + (((2 : ℝ) ^ τ - 1) - (τ * Real.log 2 + τ ^ 2 * fE τ)) := by ring
    rw [id]
    refine (abs_add_le _ _).trans ?_
    linarith only [h, ε]
  have gb : |tl * c| ≤ |tl| * (6933 / 10000) := pm le_rfl hcb
  have rcb : |rr * c| ≤ 14 / 1000 := (pm rrb hcb).trans (by norm_num)
  have ob : |rr * c + 1| ≤ 102 / 100 := by
    have := abs_add_le (rr * c) 1; rw [abs_one] at this; linarith only [this, rcb]
  have oe : |o - (rr * c + 1)| ≤ 1 / 2 ^ 51 := by linarith only [ho, ob]
  have obb : |o| ≤ 103 / 100 := by have := abs_le_of_sub oe; linarith only [this, ob]
  have To : |Tt * o| ≤ 1 / 2 ^ 53 * (103 / 100) := pm hT obb
  have Xe : |Tt * o + g| ≤ |tl| * (6934 / 10000) + 1 / 2 ^ 52 := by
    have a := abs_add_le (Tt * o) g
    have b := abs_le_of_sub hg
    linarith only [a, b, gb, To, t0]
  have Xb : |X| ≤ |tl| * (6935 / 10000) + 1 / 2 ^ 51 := by
    have := abs_le_of_sub hX; linarith only [this, Xe, t0]
  have qp : |e2 * qe| ≤ 1 / 1000000 := (pm e2b qeb).trans (by norm_num)
  have Me : |e2 * qe + X| ≤ |tl| * (6935 / 10000) + 11 / 10000000 := by
    have := abs_add_le (e2 * qe) X; linarith only [this, qp, Xb]
  have rtl : |rr * c + tl * c| ≤ 1387 / 1000000 := by
    have e : rr * c + tl * c = (rr + tl) * c := by ring
    rw [e]; exact (pm rt hcb).trans (by norm_num)
  have Mb : |rr * c + M| ≤ 14 / 10000 := by
    have a := abs_add_le (rr * c + tl * c) (e2 * qe + (Tt * o) + (g - tl * c) + (X - (Tt * o + g)) +
      (M - (e2 * qe + X)))
    rw [show rr * c + tl * c + (e2 * qe + (Tt * o) + (g - tl * c) + (X - (Tt * o + g)) +
      (M - (e2 * qe + X))) = rr * c + M by ring] at a
    have b := abs_add_le (e2 * qe + (Tt * o) + (g - tl * c) + (X - (Tt * o + g))) (M - (e2 * qe +
        X))
    have b' := abs_add_le (e2 * qe + (Tt * o) + (g - tl * c)) (X - (Tt * o + g))
    have b'' := abs_add_le (e2 * qe + (Tt * o)) (g - tl * c)
    have b3 := abs_add_le (e2 * qe) (Tt * o)
    linarith only [a, b, b', b'', b3, rtl, qp, To, hg, hX, hM, gb, Xe, Me, ht]
  have qb : |q| ≤ 15 / 10000 := by have := abs_le_of_sub hq; linarith only [this, Mb]
  refine ⟨qb, ?_⟩
  have TT : |Tt * (rr * c + 1 - (2 : ℝ) ^ τ)| ≤ 1 / 2 ^ 53 * (7 / 10 * |tl| + 1 / 100000) := by
    refine pm hT ?_
    have id : rr * c + 1 - (2 : ℝ) ^ τ = (rr - d) * c + (d + tl) * (c - Real.log 2) - tl * c +
        ((d + tl) - τ) * Real.log 2 - ((2 : ℝ) ^ τ - 1 - τ * Real.log 2) +
        (tl * c - tl * c) := by ring
    rw [id, sub_self, add_zero]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
    linarith only [rc, cL, gb, tL, E2, ht, t0]
  have To' : |Tt * (o - (rr * c + 1))| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 51) := pm hT oe
  have id : q - ((1 + Tt) * (2 : ℝ) ^ τ - 1) = (q - (rr * c + M)) + (M - (e2 * qe + X)) +
      (e2 * qe - re * re * fE re) + (re * re * fE re - τ * τ * fE τ) + (X - (Tt * o + g)) +
      Tt * (o - (rr * c + 1)) + (g - tl * c) + (rr - d) * c + (d + tl) * (c - Real.log 2) +
      ((d + tl) - τ) * Real.log 2 + (τ * Real.log 2 + τ ^ 2 * fE τ - ((2 : ℝ) ^ τ - 1)) +
      Tt * (rr * c + 1 - (2 : ℝ) ^ τ) := by ring
  have qr : |q - (rr * c + M)| ≤ 1 / 4503599627370496 * (14 / 10000) + 1 / 2 ^ 200 := by
    linarith only [hq, Mb]
  have Mr : |M - (e2 * qe + X)| ≤ 1 / 4503599627370496 * (|tl| * (6935 / 10000) + 11 / 10000000) +
      1 / 2 ^ 200 := by linarith only [hM, Me]
  have Xr : |X - (Tt * o + g)| ≤ 1 / 4503599627370496 * (|tl| * (6934 / 10000) + 1 / 2 ^ 52) +
      1 / 2 ^ 200 := by linarith only [hX, Xe]
  have gr : |g - tl * c| ≤ 1 / 4503599627370496 * (|tl| * (6933 / 10000)) + 1 / 2 ^ 200 := by
    linarith only [hg, gb]
  have ε' : |τ * Real.log 2 + τ ^ 2 * fE τ - ((2 : ℝ) ^ τ - 1)| ≤ 1 / 2 ^ 68 := ε
  rw [id]
  refine (abs_sum12 _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith only [qr, Mr, qeq, lip, Xr, To', gr, rc, cL, tL, ε', TT, t0]

/-- **The bracket**, in every mode. -/
theorem kq_spec (md : Mode) {rr tl Tt : Binary64} {d τ : ℝ} (fr : Fin64 rr) (ft : Fin64 tl)
    (fT : Fin64 Tt) (hd : |val rr - d| ≤ 1 / 4503599627370496 * |d| + 1 / 2 ^ 200)
    (hρ : |d + val tl| ≤ 1998 / 1000000) (ht : |val tl| ≤ 1 / 64) (hT : |val Tt| ≤ 1 / 2 ^ 53)
    (hτ : |τ - (d + val tl)| ≤ 12 / 2 ^ 53 * |val tl| + 1 / 2 ^ 67) :
    Fin64 (kq md rr tl Tt) ∧ |val (kq md rr tl Tt)| ≤ 15 / 10000 ∧
      |val (kq md rr tl Tt) - ((1 + val Tt) * (2 : ℝ) ^ τ - 1)| ≤
        15 / 2 ^ 53 * |val tl| + 9 / 10 / 2 ^ 60 - 1 / 2 ^ 88 := by
  obtain ⟨fc, vc⟩ := con wLN (6243314768165359 / 9007199254740992) (by decide +kernel)
  obtain ⟨f1, v1⟩ := con w1 1 (by decide +kernel)
  obtain ⟨f5, v5⟩ := con wE5 (6149018647146691 / 4611686018427387904) (by decide +kernel)
  obtain ⟨f4, v4⟩ := con wE4 (5544474293546773 / 576460752303423488) (by decide +kernel)
  obtain ⟨f3, v3⟩ := con wE3 (7998985059213499 / 144115188075855872) (by decide +kernel)
  obtain ⟨f2, v2⟩ := con wE2 (2163768014451041 / 9007199254740992) (by decide +kernel)
  push_cast at vc v1 v2 v3 v4 v5
  have hc : |val (d64 wLN) - Real.log 2| ≤ 84 / 100 / 2 ^ 55 := by rw [vc]; exact LN_spec
  have lb : |val (d64 wLN)| ≤ 1 := by rw [vc, abs_of_pos (by norm_num)]; norm_num
  have b1 : |val (d64 w1)| ≤ 1 := by rw [v1, abs_one]
  have b2 : |val (d64 wE2)| ≤ 1 := by rw [v2, abs_of_pos (by norm_num)]; norm_num
  have b3 : |val (d64 wE3)| ≤ 1 := by rw [v3, abs_of_pos (by norm_num)]; norm_num
  have b4 : |val (d64 wE4)| ≤ 1 := by rw [v4, abs_of_pos (by norm_num)]; norm_num
  have b5 : |val (d64 wE5)| ≤ 1 := by rw [v5, abs_of_pos (by norm_num)]; norm_num
  have d1 : |d| ≤ 1 := by
    have := abs_sub (d + val tl) (val tl); rw [add_sub_cancel_right] at this
    linarith only [this, hρ, ht]
  have rb : |val rr| ≤ 2 := by
    have := abs_le_of_sub hd; linarith only [this, d1]
  have tb : |val tl| ≤ 1 := ht.trans (by norm_num)
  have Tb : |val Tt| ≤ 1 := hT.trans (by norm_num)
  -- finiteness and magnitudes
  have step : ∀ {a b c : Binary64} {A B C : ℝ}, Fin64 a → Fin64 b → Fin64 c → |val a| ≤ A → |val b|
      ≤ B →
      |val c| ≤ C → A * B + C ≤ 2 ^ 100 → Fin64 (ExecFloat.Binary.fma a b c md) ∧
      |val (ExecFloat.Binary.fma a b c md) - (val a * val b + val c)| ≤
        1 / 4503599627370496 * |val a * val b + val c| + 1 / 2 ^ 200 ∧
      |val (ExecFloat.Binary.fma a b c md)| ≤ 2 * (A * B + C) + 1 := by
    intro a b c A B C fa fb fc' hA hB hC h
    obtain ⟨f, e⟩ := fmaE md fa fb fc' hA hB hC h
    have m := pm hA hB
    have s := (abs_add_le (val a * val b) (val c)).trans (add_le_add m hC)
    exact ⟨f, e, by have := abs_le_of_sub e; linarith only [this, s, abs_nonneg (val a * val b +
        val c)]⟩
  obtain ⟨fre, ere⟩ := addM_err md fr ft (by
    exact (abs_add_le _ _).trans ((add_le_add rb tb).trans (by norm_num)))
  have ere' : |val (ExecFloat.Binary.add rr tl md) - (val rr + val tl)| ≤
      1 / 4503599627370496 * |val rr + val tl| + 1 / 2 ^ 200 :=
    ere.trans (add_le_add (le_of_eq (by rw [u]; norm_num)) (by rw [η]; norm_num))
  have bre : |val (ExecFloat.Binary.add rr tl md)| ≤ 7 := by
    have := abs_le_of_sub ere'
    have s := (abs_add_le (val rr) (val tl)).trans (add_le_add rb tb)
    linarith only [this, s]
  set re := ExecFloat.Binary.add rr tl md with hre
  have m2 := pm bre bre
  obtain ⟨fe2, ee2⟩ := mulM_err md fre fre (m2.trans (by norm_num))
  have ee2' : |val (ExecFloat.Binary.mul re re md) - val re * val re| ≤
      1 / 4503599627370496 * |val re * val re| + 1 / 2 ^ 200 :=
    ee2.trans (add_le_add (le_of_eq (by rw [u]; norm_num)) (by rw [η]; norm_num))
  have be2 : |val (ExecFloat.Binary.mul re re md)| ≤ 99 := by
    have := abs_le_of_sub ee2'; linarith only [this, m2]
  set e2 := ExecFloat.Binary.mul re re md with he2
  obtain ⟨f54, e54, m54⟩ := step (A := 7) (B := 1) (C := 1) fre f5 f4 bre b5 b4 (by norm_num)
  obtain ⟨f32, e32, m32⟩ := step (A := 7) (B := 1) (C := 1) fre f3 f2 bre b3 b2 (by norm_num)
  obtain ⟨fqe, eqe, mqe⟩ := step (A := 99) (B := 17) (C := 17) fe2 f54 f32 be2
    (m54.trans (by norm_num)) (m32.trans (by norm_num)) (by norm_num)
  obtain ⟨fg, eg⟩ := mulM_err md ft fc ((pm tb lb).trans (by norm_num))
  have eg' : |val (ExecFloat.Binary.mul tl (d64 wLN) md) - val tl * val (d64 wLN)| ≤
      1 / 4503599627370496 * |val tl * val (d64 wLN)| + 1 / 2 ^ 200 :=
    eg.trans (add_le_add (le_of_eq (by rw [u]; norm_num)) (by rw [η]; norm_num))
  have bg : |val (ExecFloat.Binary.mul tl (d64 wLN) md)| ≤ 3 := by
    have := abs_le_of_sub eg'; linarith only [this, pm tb lb]
  obtain ⟨fo, eo, mo⟩ := step (A := 2) (B := 1) (C := 1) fr fc f1 rb lb b1 (by norm_num)
  obtain ⟨fX, eX, mX⟩ := step (A := 1) (B := 7) (C := 3) fT fo fg Tb (mo.trans (by norm_num)) bg
    (by norm_num)
  obtain ⟨fM, eM, mM⟩ := step (A := 99) (B := 3600) (C := 21) fe2 fqe fX be2 (mqe.trans (by
      norm_num))
    (mX.trans (by norm_num)) (by norm_num)
  obtain ⟨fq, eq, -⟩ := step (A := 2) (B := 1) (C := 800000) fr fc fM rb lb (mM.trans (by norm_num))
    (by norm_num)
  rw [v5, v4] at e54
  rw [v3, v2] at e32
  rw [v1] at eo
  have R := real (c := val (d64 wLN)) hd hρ ht hT hτ hc ere' ee2' e54 e32 eqe eg' eo eX eM eq
  exact ⟨fq, R.1, R.2⟩

end Mathri.Pow.F64.AnyMode
