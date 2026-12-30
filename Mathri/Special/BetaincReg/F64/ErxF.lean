/-
`erfcx(s)/2` as a pair for a pair `s` in `[0, 4]`, within `1/7 u` (`exG_spec`): the polynomial of `Mathri.Special.BetaincReg.F64.Erx`, in doubles
from degree 2 and in pairs below.
-/
module

public import Mathri.Special.BetaincReg.F64.Add1
public import Mathri.Special.BetaincReg.F64.DWMul
public import Mathri.Special.BetaincReg.F64.DWDiv
public import Mathri.Special.BetaincReg.F64.HornerE
public import Mathri.Special.BetaincReg.F64.Tab.EX
public import FloatLib.Numerics.SpecialFunctions.Erfcx
import Mathri.Special.BetaincReg.F64.Erx
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.Special.Real.ErfcxLip
import Mathri.Special.Gelu.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

set_option exponentiation.threshold 2000

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem P {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

variable {b : Bool} {s : Pair} {S : ℝ}

/-! ## The program -/

/-- `erfcx(s)/2`. -/
def exG (b : Bool) (s : Pair) : Pair :=
  let iv := pDivN b (d64 0x3ff0000000000000, d64 0) (pAd1 (d64 0x3ff8000000000000) s)
  let z := pAd1 (d64 (Tab.EX.exZ.getD 1 0).toNat) (pMulD b iv (d64 (Tab.EX.exZ.getD 0 0).toNat))
  let e := hF b z.1 (fun w : BitVec 64 => d64 w.toNat) Tab.EX.exP
  let p := pAd2 (pMulD b z e) (d64 (Tab.EX.exA.getD 2 0).toNat, d64 (Tab.EX.exA.getD 3 0).toNat)
  let p := pAd2 (pMul b p z) (d64 (Tab.EX.exA.getD 0 0).toNat, d64 (Tab.EX.exA.getD 1 0).toNat)
  pMul b p iv

private def exA (b : Bool) : Option SL.AV := hA b (avB (2 ^ 256 + 2 ^ 170) (2 ^ 203 + 2 ^ 185)) cA Tab.EX.exP

private def exAOK (b : Bool) : Bool := (exA b).any fun r => r.p == 0 && decide (r.e ≤ 2 ^ 203 / 20) && decide (r.m ≤ 2 ^ 256 / 40)

private theorem exA_ok : ∀ b, exAOK b = true := by decide +kernel

private theorem consts : (Tab.EX.exA ++ Tab.EX.exP ++ Tab.EX.exZ).all ivOK = true ∧
    (|iv (Tab.EX.exA.getD 1 0)| * 2 ^ 50 ≤ |iv (Tab.EX.exA.getD 0 0)| ∧ |iv (Tab.EX.exA.getD 0 0) + iv (Tab.EX.exA.getD 1 0)| ≤ 2 ^ 130) ∧
    (|iv (Tab.EX.exA.getD 3 0)| * 2 ^ 50 ≤ |iv (Tab.EX.exA.getD 2 0)| ∧ |iv (Tab.EX.exA.getD 2 0) + iv (Tab.EX.exA.getD 3 0)| ≤ 2 ^ 128) ∧
    (-(5 * 2 ^ 130) ≤ exK ∧ exK ≤ -(4 * 2 ^ 130)) ∧ 0 ≤ exH ∧ exH ≤ 2 ^ 131 ∧ -(2 ^ 130 * 3) ≤ 3 * exH + 2 * exK ∧ 11 * exH + 2 * exK ≤ 2 ^ 130 * 11 := by
  decide +kernel

private theorem word_ok {w : BitVec 64} (hw : w ∈ Tab.EX.exA ++ Tab.EX.exP ++ Tab.EX.exZ) : Fin64 (d64 w.toNat) ∧ val (d64 w.toNat) = iv w / 2 ^ 130 := by
  have h := List.all_eq_true.1 consts.1 w hw
  exact ⟨(of_decodes h).1, by rw [eq_div_iff (by norm_num), ivOK_spec h, mul_comm]⟩

private theorem pr_ok {u v : BitVec 64} (hu : u ∈ Tab.EX.exA ++ Tab.EX.exP ++ Tab.EX.exZ) (hv : v ∈ Tab.EX.exA ++ Tab.EX.exP ++ Tab.EX.exZ)
    (h : |iv v| * 2 ^ 50 ≤ |iv u|) : Da 0 (d64 u.toNat, d64 v.toNat) (val (d64 u.toNat) + val (d64 v.toNat)) := by
  obtain ⟨f1, v1⟩ := word_ok hu
  obtain ⟨f2, v2⟩ := word_ok hv
  refine ⟨f1, f2, ?_, by simp⟩
  show |val (d64 v.toNat)| ≤ |val (d64 u.toNat)| / 2 ^ 50
  have h' : |(iv v : ℝ)| * 2 ^ 50 ≤ |(iv u : ℝ)| := by exact_mod_cast h
  rw [v1, v2, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 130), le_div_iff₀ (by positivity)]
  rw [show |(iv v : ℝ)| / 2 ^ 130 * 2 ^ 50 = |(iv v : ℝ)| * 2 ^ 50 / 2 ^ 130 by ring]
  exact div_le_div_of_nonneg_right h' (by positivity)

/-- The variable: `v = 1/(3/2 + s)` and `z = h + k v`. -/
private theorem exz_ok (b : Bool) (hs : Dw 0 s S) (h0 : 0 ≤ S) (h1 : S ≤ 4) :
    Dw 8 (pDivN b (d64 0x3ff0000000000000, d64 0) (pAd1 (d64 0x3ff8000000000000) s)) (1 / (3 / 2 + S)) ∧
      ∃ Z : ℝ, Z = (exH + exK * (1 / (3 / 2 + S))) / 2 ^ 130 ∧ |Z| ≤ 1 ∧
        Da (1 / 2 ^ 94) (pAd1 (d64 (Tab.EX.exZ.getD 1 0).toNat) (pMulD b (pDivN b (d64 0x3ff0000000000000, d64 0) (pAd1 (d64 0x3ff8000000000000) s))
          (d64 (Tab.EX.exZ.getD 0 0).toNat))) Z ∧
        |val (pAd1 (d64 (Tab.EX.exZ.getD 1 0).toNat) (pMulD b (pDivN b (d64 0x3ff0000000000000, d64 0) (pAd1 (d64 0x3ff8000000000000) s))
          (d64 (Tab.EX.exZ.getD 0 0).toNat))).1 - Z| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 18) := by
  obtain ⟨-, -, -, ⟨k1, k2⟩, k3, k4, k5, k6⟩ := consts
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x3ff8000000000000) (q := 3 / 2) (by decide +kernel)
  have vc : val (d64 0x3ff8000000000000) = 3 / 2 := by have h : val (d64 0x3ff8000000000000) = _ := vc; rw [h]; norm_num
  have aS : |S| = S := abs_of_nonneg h0
  obtain ⟨d1, -⟩ := Da.add1 (c := d64 0x3ff8000000000000) fc hs (by rw [vc]; norm_num [abs_of_pos]) (by rw [aS]; linarith only [h1]) (by norm_num)
  have p : 0 < 3 / 2 + S := by linarith only [h0]
  rw [vc] at d1
  have d2 : Dw 2 (pAd1 (d64 0x3ff8000000000000) s) (3 / 2 + S) := Da.mono d1 (by
    rw [aS, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos p]; norm_num)
  have v0 : 1 / (3 / 2 + S) ≤ 2 / 3 := by rw [div_le_iff₀ p]; linarith only [h0]
  have v1 : 2 / 11 ≤ 1 / (3 / 2 + S) := by rw [le_div_iff₀ p]; linarith only [h1]
  have R : ∀ x : ℝ, 1 / 8 ≤ |x| → |x| ≤ 8 → Rg x := fun x h1 h2 => ⟨le_trans (by norm_num) h1, h2.trans (by norm_num)⟩
  have one := Dw.single d64_one.1 d64_zero.1 d64_zero.2
  rw [d64_one.2] at one
  have g := (Dw.div b one.1 d2 (by norm_num) (by norm_num) le_rfl (by norm_num) (R _ (by norm_num) (by norm_num))
    (R _ (by rw [abs_of_pos p]; linarith only [h0]) (by rw [abs_of_pos p]; linarith only [h1]))
    (R _ (by rw [abs_of_pos (by positivity)]; linarith only [v1]) (by rw [abs_of_pos (by positivity)]; linarith only [v0]))).1
  have g' : Dw 8 (pDivN b (d64 0x3ff0000000000000, d64 0) (pAd1 (d64 0x3ff8000000000000) s)) (1 / (3 / 2 + S)) := Dw.mono g (by norm_num)
  refine ⟨g', _, rfl, ?_⟩
  generalize pDivN b (d64 0x3ff0000000000000, d64 0) (pAd1 (d64 0x3ff8000000000000) s) = i at g' ⊢
  obtain ⟨fk, vk⟩ := word_ok (w := Tab.EX.exZ.getD 0 0) (by decide +kernel)
  obtain ⟨fh, vh⟩ := word_ok (w := Tab.EX.exZ.getD 1 0) (by decide +kernel)
  change _ = (exK : ℝ) / _ at vk
  change _ = (exH : ℝ) / _ at vh
  have k1' : (-(5 * 2 ^ 130) : ℝ) ≤ exK := by exact_mod_cast k1
  have k2' : (exK : ℝ) ≤ -(4 * 2 ^ 130) := by exact_mod_cast k2
  have k3' : (0 : ℝ) ≤ exH := by exact_mod_cast k3
  have k4' : (exH : ℝ) ≤ 2 ^ 131 := by exact_mod_cast k4
  have k5' : (-(2 ^ 130 * 3) : ℝ) ≤ 3 * exH + 2 * exK := by exact_mod_cast k5
  have k6' : (11 * exH + 2 * exK : ℝ) ≤ 2 ^ 130 * 11 := by exact_mod_cast k6
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = exK / 2 ^ 130 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = exH / 2 ^ 130 := ⟨_, rfl⟩
  have K1 : -5 ≤ K := by rw [hK, le_div_iff₀ (by positivity)]; linarith only [k1']
  have K2 : K ≤ -4 := by rw [hK, div_le_iff₀ (by positivity)]; linarith only [k2']
  have H1 : 0 ≤ H := by rw [hH]; positivity
  have H2 : H ≤ 2 := by rw [hH, div_le_iff₀ (by positivity)]; linarith only [k4']
  have m1 : -3 ≤ 3 * H + 2 * K := by
    rw [hH, hK, ← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity)]; linarith only [k5']
  have m2 : 11 * H + 2 * K ≤ 11 := by
    rw [hH, hK, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity)]; linarith only [k6']
  rw [← hK] at vk
  rw [← hH] at vh
  rw [show ((exH : ℝ) + exK * (1 / (3 / 2 + S))) / 2 ^ 130 = H + 1 / (3 / 2 + S) * K by rw [hH, hK]; ring]
  generalize 1 / (3 / 2 + S) = v at *
  have n1 := mul_le_mul_of_nonneg_left v0 (show 0 ≤ -K by linarith only [K2])
  have n2 := mul_le_mul_of_nonneg_left v1 (show 0 ≤ -K by linarith only [K2])
  have Z1 : |H + v * K| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [n1, n2, m1, m2]
  have aK : |K| = -K := abs_of_neg (by linarith only [K2])
  have av : |v| = v := abs_of_pos (by linarith only [v1])
  have avK : |v * K| = -K * v := by rw [abs_mul, aK, av]; ring
  have d3 := (Dw.mulD b g' fk (by norm_num) (R _ (by rw [av]; linarith only [v1]) (by rw [av]; linarith only [v0]))
    (R _ (by rw [vk, aK]; linarith only [K2]) (by rw [vk, aK]; linarith only [K1]))
    (R _ (by rw [vk, avK]; linarith only [n2, K2]) (by rw [vk, avK]; linarith only [n1, K1]))).1
  rw [vk] at d3
  have d4 : Da (1 / 2 ^ 94 / 2) (pMulD b i (d64 (Tab.EX.exZ.getD 0 0).toNat)) (v * K) := Da.mono d3 (by rw [avK]; norm_num; linarith only [n1, K1])
  obtain ⟨g1, g2⟩ := Da.add1 (c := d64 (Tab.EX.exZ.getD 1 0).toNat) fh d4 (by rw [vh, abs_of_nonneg H1]; norm_num; linarith only [H2])
    (by rw [avK]; norm_num; linarith only [n1, K1]) (by norm_num)
  rw [vh] at g1 g2
  have g3 : Da (1 / 2 ^ 94) (pAd1 (d64 (Tab.EX.exZ.getD 1 0).toNat) (pMulD b i (d64 (Tab.EX.exZ.getD 0 0).toNat))) (H + v * K) :=
    g1.mono (by rw [avK, abs_of_nonneg H1]; norm_num; linarith only [n1, K1, H2])
  refine ⟨Z1, g3, ?_⟩
  have e := g3.err
  generalize pAd1 (d64 (Tab.EX.exZ.getD 1 0).toNat) (pMulD b i (d64 (Tab.EX.exZ.getD 0 0).toNat)) = q at *
  have := T e ((abs_neg _).trans_le g2)
  rw [show val q.1 + val q.2 - (H + v * K) + -val q.2 = val q.1 - (H + v * K) by ring] at this
  refine this.trans ?_
  norm_num; linarith only [Z1]

private theorem mul2 (b : Bool) {p q : Pair} {X Y e f x y : ℝ} (hp : Da e p X) (hq : Da f q Y) (hX : |X| ≤ x) (hY : |Y| ≤ y) (x2 : x ≤ 2) (y2 : y ≤ 2)
    (he : e ≤ 1 / 2 ^ 40) (hf : f ≤ 1 / 2 ^ 40) : Da (e * y + x * f + 1 / 2 ^ 70) (pMul b p q) (X * Y) := by
  have b1 := T hp.err hX
  have b2 := T hq.err hY
  rw [sub_add_cancel] at b1 b2
  have g := pMul_any (M := 4) b hp.self hq.self (by norm_num) (by norm_num) (b1.trans (by linarith only [x2, he])) (b2.trans (by linarith only [y2, hf]))
  have a := P b1 b2
  have c := T (T (P hp.err hY) (P hX hq.err)) (P hp.err hq.err)
  rw [show (val p.1 + val p.2 - X) * Y + X * (val q.1 + val q.2 - Y) + (val p.1 + val p.2 - X) * (val q.1 + val q.2 - Y) =
    (val p.1 + val p.2) * (val q.1 + val q.2) - X * Y by ring] at c
  have e0 := hp.E0
  have f0 := hq.E0
  have ef := mul_le_mul he hf f0 (by positivity)
  have b3 := a.trans (mul_le_mul (show e + x ≤ 4 by linarith only [x2, he]) (show f + y ≤ 4 by linarith only [y2, hf])
    (by linarith only [f0, (abs_nonneg _).trans hY]) (by norm_num))
  refine Da.mono (Da.to g c) ?_
  generalize |(val p.1 + val p.2) * (val q.1 + val q.2)| = w at b3 ⊢
  norm_num at ef b3 ⊢; linarith only [ef, b3]

private theorem add2 {p q : Pair} {X Y e f : ℝ} (hp : Da e p X) (hq : Da f q Y) (hX : |X| ≤ 4) (hY : |Y| ≤ 4) (he : e ≤ 1) (hf : f ≤ 1) :
    Da (e + f + 1 / 2 ^ 70) (pAd2 p q) (X + Y) := by
  have B : (8 : ℝ) ≤ 2 ^ 899 := by norm_num
  refine Da.mono (Da.add hp hq (by linarith only [hX, he, B]) (by linarith only [hY, hf, B])).1 ?_
  norm_num; linarith only [hX, hY, he, hf]

/-- **`erfcx/2`** of a pair in `[0, 4]`. -/
theorem exG_spec (b : Bool) (hs : Dw 0 s S) (h0 : 0 ≤ S) (h1 : S ≤ 4) : Da (1 / 7 / 2 ^ 53) (exG b s) (erfcx S / 2) ∧ Nm (exG b s) := by
  obtain ⟨g, Z, hZ, Z1, z1, z2⟩ := exz_ok b hs h0 h1
  have near := exq_near h0 h1
  rw [← hZ] at near
  have p : 0 < 3 / 2 + S := by linarith only [h0]
  have v0 : 1 / (3 / 2 + S) ≤ 2 / 3 := by rw [div_le_iff₀ p]; linarith only [h0]
  have v1 : 0 < 1 / (3 / 2 + S) := by positivity
  have key : exG b s = (let i := pDivN b (d64 0x3ff0000000000000, d64 0) (pAd1 (d64 0x3ff8000000000000) s)
      let z := pAd1 (d64 (Tab.EX.exZ.getD 1 0).toNat) (pMulD b i (d64 (Tab.EX.exZ.getD 0 0).toNat))
      pMul b (pAd2 (pMul b (pAd2 (pMulD b z (hF b z.1 (fun w : BitVec 64 => d64 w.toNat) Tab.EX.exP))
        (d64 (Tab.EX.exA.getD 2 0).toNat, d64 (Tab.EX.exA.getD 3 0).toNat)) z)
        (d64 (Tab.EX.exA.getD 0 0).toNat, d64 (Tab.EX.exA.getD 1 0).toNat)) i) := rfl
  rw [key]
  dsimp only
  generalize pDivN b (d64 0x3ff0000000000000, d64 0) (pAd1 (d64 0x3ff8000000000000) s) = i at *
  generalize pAd1 (d64 (Tab.EX.exZ.getD 1 0).toNat) (pMulD b i (d64 (Tab.EX.exZ.getD 0 0).toNat)) = z at *
  generalize 1 / (3 / 2 + S) = v at *
  -- the doubles
  obtain ⟨r, h2, h3⟩ := (Option.any_eq_true _ _).1 (exA_ok b)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
  obtain ⟨⟨rp, re⟩, rm⟩ := h3
  have g1 : (avB (2 ^ 256 + 2 ^ 170) (2 ^ 203 + 2 ^ 185)).Good 1 z.1 Z := avB_good z1.fh (Z1.trans (by norm_num)) (z2.trans (by norm_num))
  have g2 := hA_good (b := b) (f := fun w : BitVec 64 => d64 w.toNat) (r := fun w => val (d64 w.toNat)) g1 cA_good Tab.EX.exP h2
  have m' := g2.2.m
  have e' := g2.2.e
  rw [rp, pow_zero, mul_one, SL.S_eq] at m' e'
  have re' : (r.e : ℝ) ≤ 2 ^ 203 / 20 := (Nat.cast_le.2 re).trans (Nat.cast_div_le.trans (by norm_num))
  have rm' : (r.m : ℝ) ≤ 2 ^ 256 / 40 := (Nat.cast_le.2 rm).trans (Nat.cast_div_le.trans (by norm_num))
  have fe := g2.1
  obtain ⟨-, ⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ := consts
  have c0 := pr_ok (u := Tab.EX.exA.getD 0 0) (v := Tab.EX.exA.getD 1 0) (by decide +kernel) (by decide +kernel) a1
  have c1 := pr_ok (u := Tab.EX.exA.getD 2 0) (v := Tab.EX.exA.getD 3 0) (by decide +kernel) (by decide +kernel) a3
  have b0 : |val (d64 (Tab.EX.exA.getD 0 0).toNat) + val (d64 (Tab.EX.exA.getD 1 0).toNat)| ≤ 1 := by
    rw [(word_ok (w := Tab.EX.exA.getD 0 0) (by decide +kernel)).2, (word_ok (w := Tab.EX.exA.getD 1 0) (by decide +kernel)).2, ← add_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 130), div_le_one (by positivity)]
    exact_mod_cast a2
  have b1 : |val (d64 (Tab.EX.exA.getD 2 0).toNat) + val (d64 (Tab.EX.exA.getD 3 0).toNat)| ≤ 1 / 4 := by
    rw [(word_ok (w := Tab.EX.exA.getD 2 0) (by decide +kernel)).2, (word_ok (w := Tab.EX.exA.getD 3 0) (by decide +kernel)).2, ← add_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 130), div_le_iff₀ (by positivity)]
    have : |(iv (Tab.EX.exA.getD 2 0) + iv (Tab.EX.exA.getD 3 0) : ℝ)| ≤ 2 ^ 128 := by exact_mod_cast a4
    refine this.trans (by norm_num)
  unfold exF at near
  generalize (d64 (Tab.EX.exA.getD 0 0).toNat, d64 (Tab.EX.exA.getD 1 0).toNat) = q0 at c0 ⊢
  generalize (d64 (Tab.EX.exA.getD 2 0).toNat, d64 (Tab.EX.exA.getD 3 0).toNat) = q1 at c1 ⊢
  generalize val (d64 (Tab.EX.exA.getD 0 0).toNat) + val (d64 (Tab.EX.exA.getD 1 0).toNat) = A0 at *
  generalize val (d64 (Tab.EX.exA.getD 2 0).toNat) + val (d64 (Tab.EX.exA.getD 3 0).toNat) = A1 at *
  generalize hR Z (fun w : BitVec 64 => val (d64 w.toNat)) Tab.EX.exP = Q at *
  generalize hF b z.1 (fun w : BitVec 64 => d64 w.toNat) Tab.EX.exP = e at *
  have eQ : |val e - Q| ≤ 1 / 20 / 2 ^ 53 := by
    refine le_of_mul_le_mul_right (e'.trans (re'.trans (le_of_eq ?_))) (by positivity : (0 : ℝ) < 2 ^ 256); norm_num
  have mQ : |Q| ≤ 1 / 40 := by
    refine le_of_mul_le_mul_right (m'.trans (rm'.trans (le_of_eq ?_))) (by positivity : (0 : ℝ) < 2 ^ 256); ring
  have e1 : |val e| ≤ 1 / 39 := by have := T eQ mQ; rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  have z3 : |val z.1 + val z.2| ≤ 2 := by have := T z1.err Z1; rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  have s0 := pMulD_any (M := 2) b z1.self fe (by norm_num) (by norm_num) z3 (e1.trans (by norm_num))
  have s1 : Da (1 / 20 / 2 ^ 53 + 1 / 2 ^ 72) (pMulD b z e) (Z * Q) := by
    have c := T (P z1.err e1) (P Z1 eQ)
    rw [show (val z.1 + val z.2 - Z) * val e + Z * (val e - Q) = (val z.1 + val z.2) * val e - Z * Q by ring] at c
    have a := P z3 e1
    refine Da.mono (Da.to s0 c) ?_
    generalize |(val z.1 + val z.2) * val e| = w at a ⊢
    norm_num at a ⊢; linarith only [a]
  have ZQ := P Z1 mQ
  have s2 := add2 s1 c1 (ZQ.trans (by norm_num)) (b1.trans (by norm_num)) (by norm_num) (by norm_num)
  have m2 : |Z * Q + A1| ≤ 1 := (T ZQ b1).trans (by norm_num)
  have s3 := mul2 b s2 z1 m2 Z1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m3 := P m2 Z1
  have s4 := add2 s3 c0 (m3.trans (by norm_num)) (b0.trans (by norm_num)) (by norm_num) (by norm_num)
  have m4 := T m3 b0
  have av : |v| = v := abs_of_pos v1
  have s5 := mul2 b s4 g (m4.trans (by norm_num : _ ≤ (2 : ℝ))) (av.le.trans v0) le_rfl (by norm_num) (by norm_num) (by rw [av]; norm_num; linarith only [v0])
  have low : 1 / 16 ≤ erfcx S / 2 := by
    have h := Mathri.Real.erfcx_ge (c := 4) (by norm_num)
    have a := Gelu.erfcx_anti (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 4)) h1
    have q : 11 / 10 ≤ 2 / √Real.pi := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos), ← le_div_iff₀' (by norm_num), Real.sqrt_le_left (by norm_num)]
      exact Real.pi_lt_d4.le.trans (by norm_num)
    norm_num at h; linarith only [h, a, q]
  refine ⟨?_, ?_⟩
  swap
  · -- the last product is normalized
    have l1 : 1 / 17 ≤ |(Z * Q + A1) * Z + A0| * v := by
      rw [show (A0 + Z * (A1 + Z * Q)) * v = ((Z * Q + A1) * Z + A0) * v by ring] at near
      have := (abs_le.1 near).1
      have k := le_abs_self (((Z * Q + A1) * Z + A0) * v)
      rw [abs_mul, av] at k
      norm_num at this; linarith only [this, k, low]
    have l2 : 1 / 17 ≤ |(Z * Q + A1) * Z + A0| := l1.trans (mul_le_of_le_one_right (abs_nonneg _) (v0.trans (by norm_num)))
    have l3 : 1 / 40 ≤ v := by
      have := mul_le_mul_of_nonneg_right m4 v1.le
      linarith only [l1, this, v1]
    have e4 := s4.err
    have e5 := g.err
    rw [av] at e5
    generalize pAd2 (pMul b (pAd2 (pMulD b z e) q1) z) q0 = p4 at *
    obtain ⟨p1, p2⟩ : 1 / 20 ≤ |val p4.1 + val p4.2| ∧ |val p4.1 + val p4.2| ≤ 3 := by
      have t1 := abs_sub_abs_le_abs_sub ((Z * Q + A1) * Z + A0) (val p4.1 + val p4.2)
      have t2 := abs_sub_abs_le_abs_sub (val p4.1 + val p4.2) ((Z * Q + A1) * Z + A0)
      rw [abs_sub_comm] at t1
      constructor
      · have := t1.trans e4; norm_num at this; linarith only [this, l2]
      · have := t2.trans e4; norm_num at this; linarith only [this, m4]
    obtain ⟨i1, i2⟩ : 1 / 50 ≤ |val i.1 + val i.2| ∧ |val i.1 + val i.2| ≤ 1 := by
      have t1 := abs_sub_abs_le_abs_sub v (val i.1 + val i.2)
      have t2 := abs_sub_abs_le_abs_sub (val i.1 + val i.2) v
      rw [abs_sub_comm] at t1
      rw [av] at t1 t2
      constructor
      · have := t1.trans e5; norm_num at this; linarith only [this, l3, v0]
      · have := t2.trans e5; norm_num at this; linarith only [this, v0]
    have B : (3 : ℝ) ≤ 2 ^ 890 := by norm_num
    have C : (1 : ℝ) / 2 ^ 890 ≤ 1 / 1000 := by norm_num
    exact (Dw.mul b s4.self g.self (by norm_num) (by norm_num) ⟨by linarith only [C, p1], by linarith only [B, p2]⟩ ⟨by linarith only [C, i1], by linarith only [B, i2]⟩
      ⟨by rw [abs_mul]; have := mul_le_mul p1 i1 (by norm_num) (abs_nonneg _); linarith only [C, this],
        by rw [abs_mul]; have := mul_le_mul p2 i2 (abs_nonneg _) (by norm_num); linarith only [B, this]⟩).2
  refine Da.mono (Da.to s5 (F := 9 / 100 / 2 ^ 53) (by rw [show ((Z * Q + A1) * Z + A0) * v = (A0 + Z * (A1 + Z * Q)) * v by ring]; exact near)) ?_
  rw [av]
  norm_num; linarith only [v0]

end Mathri.Special.BetaincReg.F64
