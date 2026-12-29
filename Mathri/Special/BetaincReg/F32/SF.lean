/-
The correction `S(c, m, w)` of the uniform form in binary64 (`sF`), near `sR` of the table (`sF_near`).
-/
module

public import Mathri.Special.BetaincReg.F32.SData
public import Mathri.Special.BetaincReg.UniData
public import Mathri.Special.BetaincReg.UniSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc
open Mathri.Erf (dq)

/-- `m, m², m⁴, m⁸, w, w², w⁴, w⁸`. -/
def sVs (M W : Binary64) : List Binary64 :=
  let M2 := M * M
  let M4 := M2 * M2
  let W2 := W * W
  let W4 := W2 * W2
  [M, M2, M4, M4 * M4, W, W2, W4, W4 * W4]

def sF (f : Bool) (C M W : Binary64) : Binary64 :=
  let vs := sVs M W
  let s := fun p : Pl => p.run f vs
  let C2 := C * C
  ma f (C2 * C2) (ma f C (s sP5) (s sP4)) (ma f C2 (ma f C (s sP3) (s sP2)) (ma f C (s sP1) (s sP0)))

private def sEs : List (ℕ × ℕ) := [(1, 0), (2, 0), (4, 0), (8, 0), (0, 1), (0, 2), (0, 4), (0, 8)]
private def sBs : List ℚ := [1, 1, 1, 1, 1 / 3, 1 / 9, 1 / 81, 1 / 6561]
private def sNs : List ℕ := [20, 41, 83, 167, 20, 41, 83, 167]

private def sP : ℕ → Pl
  | 0 => sP0 | 1 => sP1 | 2 => sP2 | 3 => sP3 | 4 => sP4 | _ => sP5

/-- The terms of a row of `sT`. -/
private def rowT (R : List (List ℤ)) : List (ℕ × ℕ × ℚ) :=
  (R.zipIdx.flatMap fun r => r.1.zipIdx.map fun z => (z.2, r.2, (z.1 : ℚ) / 2 ^ 80)).filter fun t => t.2.2 ≠ 0

private theorem sP_ok : ∀ i < 6, (sP i).ok sBs = true ∧ (sP i).lt 8 = true ∧ (sP i).ct sNs ≤ 1000 ∧ (sP i).ab sBs ≤ 2 / 5 ∧
    1 / 2 ^ 20 ≤ (sP i).ab sBs := by decide +kernel
private theorem s_len : sT.length = 6 := by decide +kernel
private theorem sP_tm : ∀ i < 6, ((sP i).tm sEs).isPerm (rowT (sT.getD i [])) = true := by decide +kernel

private theorem ab01 : (sP 0).ab sBs + (sP 1).ab sBs / 4 + ((sP 2).ab sBs + (sP 3).ab sBs / 4) / 16 + ((sP 4).ab sBs + (sP 5).ab sBs / 4) / 256 ≤ 81 / 200 := by
  decide +kernel

private theorem sum_ne (m w : ℝ) : ∀ l : List (ℕ × ℕ × ℚ), ((l.filter fun t => t.2.2 ≠ 0).map (Pl.tv m w)).sum = (l.map (Pl.tv m w)).sum
  | [] => rfl
  | t :: l => by
    by_cases h : t.2.2 = 0
    · rw [List.filter_cons_of_neg (by simp [h]), sum_ne m w l, List.map_cons, List.sum_cons, Pl.tv, h]; simp
    · rw [List.filter_cons_of_pos (by simp [h]), List.map_cons, List.sum_cons, sum_ne m w l, List.map_cons, List.sum_cons]

private theorem t1_sum (m w : ℝ) (k : ℕ) : ∀ (l : List ℤ) (n : ℕ),
    (((l.zipIdx n).map fun z => (z.2, k, (z.1 : ℚ) / 2 ^ 80)).map (Pl.tv m w)).sum = t1 Alg.re m l / 2 ^ 80 * (m ^ n * w ^ k)
  | [], n => by simp [t1, tab, Alg.re]
  | [a], n => by simp [t1, tab, Alg.re, Pl.tv]
  | a :: b :: l, n => by
    have ih := t1_sum m w k (b :: l) (n + 1)
    rw [List.zipIdx_cons, List.map_cons, List.map_cons, List.sum_cons, ih]
    have e : t1 Alg.re m (a :: b :: l) = a + m * t1 Alg.re m (b :: l) := rfl
    rw [e, Pl.tv, pow_succ]; push_cast; ring

private theorem t2_sum (m w : ℝ) : ∀ (R : List (List ℤ)) (n : ℕ),
    (((R.zipIdx n).flatMap fun r => r.1.zipIdx.map fun z => (z.2, r.2, (z.1 : ℚ) / 2 ^ 80)).map (Pl.tv m w)).sum = t2 Alg.re w m R / 2 ^ 80 * w ^ n
  | [], n => by simp [t2, tab, Alg.re]
  | [a], n => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.sum_append, t1_sum]
    simp [t2, tab]
  | a :: b :: R, n => by
    have ih := t2_sum m w (b :: R) (n + 1)
    rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.sum_append, ih, t1_sum]
    have e : t2 Alg.re w m (a :: b :: R) = t1 Alg.re m a + w * t2 Alg.re w m (b :: R) := rfl
    rw [e, pow_succ, pow_zero]; ring

private theorem re_row (m w : ℝ) {i : ℕ} (hi : i < 6) :
    (sP i).re [m, m ^ 2, m ^ 4, m ^ 8, w, w ^ 2, w ^ 4, w ^ 8] = t2 Alg.re w m (sT.getD i []) / 2 ^ 80 := by
  have h : ∀ j, [m, m ^ 2, m ^ 4, m ^ 8, w, w ^ 2, w ^ 4, w ^ 8].getD j 0 = m ^ (sEs.getD j (0, 0)).1 * w ^ (sEs.getD j (0, 0)).2 ∨ sEs.length ≤ j := by
    intro j
    rcases Nat.lt_or_ge j 8 with q | q
    · left; interval_cases j <;> simp [sEs]
    · right; exact q
  rw [Pl.re_tm h _ (sP_ok i hi).2.1, ((List.isPerm_iff.1 (sP_tm i hi)).map _).sum_eq, rowT, sum_ne, t2_sum]; simp

theorem sR_eq (c w m : ℝ) : sR c w m =
    c ^ 2 * c ^ 2 * (c * (t2 Alg.re w m (sT.getD 5 []) / 2 ^ 80) + t2 Alg.re w m (sT.getD 4 []) / 2 ^ 80) +
      (c ^ 2 * (c * (t2 Alg.re w m (sT.getD 3 []) / 2 ^ 80) + t2 Alg.re w m (sT.getD 2 []) / 2 ^ 80) +
        (c * (t2 Alg.re w m (sT.getD 1 []) / 2 ^ 80) + t2 Alg.re w m (sT.getD 0 []) / 2 ^ 80)) := by
  have key : ∀ l : List (List (List ℤ)), l.length = 6 → t3 Alg.re c w m l / 2 ^ 80 =
      c ^ 2 * c ^ 2 * (c * (t2 Alg.re w m (l.getD 5 []) / 2 ^ 80) + t2 Alg.re w m (l.getD 4 []) / 2 ^ 80) +
      (c ^ 2 * (c * (t2 Alg.re w m (l.getD 3 []) / 2 ^ 80) + t2 Alg.re w m (l.getD 2 []) / 2 ^ 80) +
        (c * (t2 Alg.re w m (l.getD 1 []) / 2 ^ 80) + t2 Alg.re w m (l.getD 0 []) / 2 ^ 80)) := by
    intro l hl
    match l, hl with
    | [a0, a1, a2, a3, a4, a5], _ =>
      have e : t3 Alg.re c w m [a0, a1, a2, a3, a4, a5] = t2 Alg.re w m a0 + c * (t2 Alg.re w m a1 + c * (t2 Alg.re w m a2 +
        c * (t2 Alg.re w m a3 + c * (t2 Alg.re w m a4 + c * t2 Alg.re w m a5)))) := rfl
      rw [e]; simp only [List.getD_cons_zero, List.getD_cons_succ]; ring
  exact key sT s_len

/-- **`S`.** -/
theorem sF_near (f : Bool) {C M W : Binary64} {c m w : ℝ} (hC : Nr 20 C c) (c0 : 1 / 2 ^ 130 ≤ c) (c1 : c ≤ 1 / 4) (hM : Ab 20 M m 1)
    (hW : Ab 20 W w (1 / 3)) : Ab 4000 (sF f C M W) (sR c w m) (81 / 200) := by
  have m1 : ∀ {z : ℝ}, 1 / 2 ^ 600 ≤ z → z ≤ 2 ^ 20 → Mid z := fun h1 h2 => mid_of (n := 600) (by norm_num) h1 (h2.trans (by norm_num))
  have M2 := hM.mul hM (m1 (by norm_num) (by norm_num)) (by norm_num)
  have M4 := M2.mul M2 (m1 (by norm_num) (by norm_num)) (by norm_num)
  have M8 := M4.mul M4 (m1 (by norm_num) (by norm_num)) (by norm_num)
  have W2 := hW.mul hW (m1 (by norm_num) (by norm_num)) (by norm_num)
  have W4 := W2.mul W2 (m1 (by norm_num) (by norm_num)) (by norm_num)
  have W8 := W4.mul W4 (m1 (by norm_num) (by norm_num)) (by norm_num)
  have hv : ∀ i < sBs.length, Ab (sNs.getD i 0) ((sVs M W).getD i (ExecFloat.Binary.ofNatBits 0))
      ([m, m ^ 2, m ^ 4, m ^ 8, w, w ^ 2, w ^ 4, w ^ 8].getD i 0) ((sBs.getD i 0 : ℚ) : ℝ) := by
    intro i hi
    have hi : i < 8 := hi
    have p2 : ∀ z : ℝ, z * z = z ^ 2 := fun z => by ring
    have p4 : ∀ z : ℝ, z * z * (z * z) = z ^ 4 := fun z => by ring
    have p8 : ∀ z : ℝ, z * z * (z * z) * (z * z * (z * z)) = z ^ 8 := fun z => by ring
    rw [p2] at M2 W2; rw [p4] at M4 W4; rw [p8] at M8 W8
    interval_cases i
    · simpa [sNs, sBs, sVs] using hM
    · simpa [sNs, sBs, sVs] using M2
    · simpa [sNs, sBs, sVs] using M4
    · simpa [sNs, sBs, sVs] using M8
    · simpa [sNs, sBs, sVs] using hW
    · change Ab 41 (W * W) (w ^ 2) (((1 / 9 : ℚ)) : ℝ)
      exact W2.mono (by norm_num) (by norm_num)
    · change Ab 83 (W * W * (W * W)) (w ^ 4) (((1 / 81 : ℚ)) : ℝ)
      exact W4.mono (by norm_num) (by norm_num)
    · change Ab 167 (W * W * (W * W) * (W * W * (W * W))) (w ^ 8) (((1 / 6561 : ℚ)) : ℝ)
      exact W8.mono (by norm_num) (by norm_num)
  have c00 : 0 < c := lt_of_lt_of_le (by positivity) c0
  have S : ∀ i < 6, Ab 1000 ((sP i).run f (sVs M W)) (t2 Alg.re w m (sT.getD i []) / 2 ^ 80) (((sP i).ab sBs : ℚ) : ℝ) ∧
      (1 : ℝ) / 2 ^ 20 ≤ (((sP i).ab sBs : ℚ) : ℝ) ∧ (((sP i).ab sBs : ℚ) : ℝ) ≤ 2 / 5 := fun i hi => by
    obtain ⟨o1, -, o3, o4, o5⟩ := sP_ok i hi
    have := Pl.near f hv (sP i) o1 (o3.trans (by norm_num))
    rw [re_row m w hi] at this
    refine ⟨this.mono o3 le_rfl, ?_, ?_⟩
    · have := (Rat.cast_le (K := ℝ)).2 o5; push_cast at this; exact this
    · have := (Rat.cast_le (K := ℝ)).2 o4; push_cast at this; exact this
  have tot := (Rat.cast_le (K := ℝ)).2 ab01
  push_cast at tot
  obtain ⟨S0, l0, u0⟩ := S 0 (by norm_num)
  obtain ⟨S1, l1, u1⟩ := S 1 (by norm_num)
  obtain ⟨S2, l2, u2⟩ := S 2 (by norm_num)
  obtain ⟨S3, l3, u3⟩ := S 3 (by norm_num)
  obtain ⟨S4, l4, u4⟩ := S 4 (by norm_num)
  obtain ⟨S5, l5, u5⟩ := S 5 (by norm_num)
  generalize (((sP 0).ab sBs : ℚ) : ℝ) = b0 at *
  generalize (((sP 1).ab sBs : ℚ) : ℝ) = b1 at *
  generalize (((sP 2).ab sBs : ℚ) : ℝ) = b2 at *
  generalize (((sP 3).ab sBs : ℚ) : ℝ) = b3 at *
  generalize (((sP 4).ab sBs : ℚ) : ℝ) = b4 at *
  generalize (((sP 5).ab sBs : ℚ) : ℝ) = b5 at *
  have hC' : Ab 20 C c (1 / 4) := hC.mono le_rfl c1
  have C2 := hC'.mul hC' (m1 (by norm_num) (by norm_num)) (by norm_num)
  have C4 := C2.mul C2 (m1 (by norm_num) (by norm_num)) (by norm_num)
  have j : ∀ {p q r : ℝ}, 1 / 2 ^ 30 ≤ p → p ≤ 1 → 1 / 2 ^ 20 ≤ q → q ≤ 1 → 1 / 2 ^ 20 ≤ r → r ≤ 1 → Mid (p * q) ∧ Mid (p * q + r) := by
    intro p q r h1 h2 h3 h4 h5 h6
    have k1 := mul_le_mul h1 h3 (by positivity) (le_trans (by positivity) h1)
    have k2 := mul_le_mul h2 h4 (le_trans (by positivity) h3) zero_le_one
    norm_num at k1 k2 h5
    exact ⟨m1 (le_trans (by norm_num) k1) (by norm_num; linarith only [k2]), m1 (le_trans (by norm_num) h5 |>.trans (by linarith only [k1] : r ≤ p * q + r)) (by norm_num; linarith only [k2, h6])⟩
  have o4 : (1 : ℝ) / 2 ^ 30 ≤ 1 / 4 := by norm_num
  obtain ⟨a1, a2⟩ := j o4 (by norm_num) l5 (by linarith only [u5]) l4 (by linarith only [u4])
  have R1 := ab_ma f (N := 1021) hC' S5 S4 a1 a2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a3, a4⟩ := j o4 (by norm_num) l3 (by linarith only [u3]) l2 (by linarith only [u2])
  have R2 := ab_ma f (N := 1021) hC' S3 S2 a3 a4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a5, a6⟩ := j o4 (by norm_num) l1 (by linarith only [u1]) l0 (by linarith only [u0])
  have R3 := ab_ma f (N := 1021) hC' S1 S0 a5 a6 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a7, a8⟩ := j (p := 1 / 4 * (1 / 4)) (q := 1 / 4 * b3 + b2) (r := 1 / 4 * b1 + b0) (by norm_num) (by norm_num) (by linarith only [l2, l3])
    (by linarith only [u2, u3]) (by linarith only [l0, l1]) (by linarith only [u0, u1])
  have R4 := ab_ma f (N := 1100) C2 R2 R3 a7 a8 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a9, a10⟩ := j (p := 1 / 4 * (1 / 4) * (1 / 4 * (1 / 4))) (q := 1 / 4 * b5 + b4) (r := 1 / 4 * (1 / 4) * (1 / 4 * b3 + b2) + (1 / 4 * b1 + b0)) (by norm_num) (by norm_num)
    (by linarith only [l4, l5]) (by linarith only [u4, u5]) (by linarith only [l0, l1, l2, l3]) (by linarith only [u0, u1, u2, u3])
  have R5 := ab_ma f (N := 1200) C4 R1 R4 a9 a10 (by norm_num) (by norm_num) (by norm_num)
  have e := sR_eq c w m
  rw [pow_two c] at e
  rw [e]
  exact R5.mono (by norm_num) (by linarith only [tot])

end Mathri.Special.BetaincReg.F32
