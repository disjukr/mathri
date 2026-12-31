/-
The slow path (`coldF`): the smaller of `x` and `1 - x` by bisection over the words of the binary32 numbers up to 1/2 and the middles between them,
32 comparisons, for the few starts whose step fails its check. `cold_ok`: the result is within an ulp.
-/
module

public import Mathri.Special.BetaincInv.F32.Res
public import Mathri.Special.BetaincInv.F32.Fin
public import Mathri.Special.BetaincInv.F32.Bis
import Mathri.Special.BetaincInv.F32.Zf
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.BetaincReg.F32.Far
import Mathri.F32.Interval
import Mathri.F32.EFT
import Mathri.F64.Scale
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- The number of a word. -/
abbrev wf (w : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits w.toNat

/-- The point `n`: the number of the word `n/2`, or for an odd `n` the middle to the next one. -/
def hvF (n : BitVec 32) : Binary64 := c64 wHalf * (extF (wf (n >>> 1)) + extF (wf ((n + 1#32) >>> 1)))

/-- One step up by `k` unless the root is below; `c` compares. -/
def bs1 (c : BitVec 32 → Bool) (n k : BitVec 32) : BitVec 32 :=
  let m := n + k
  if (0x7e000000#32).ult m then n else if c m then n else m

/-- `2^j` steps, by `k`, `k/2`, …. -/
def bsF (c : BitVec 32 → Bool) : ℕ → BitVec 32 → BitVec 32 → BitVec 32
  | 0, n, k => bs1 c n k
  | j + 1, n, k => bsF c j (bsF c j n k) (k >>> (2 ^ j))

/-- **The slow path.** -/
def coldF (f : Bool) (A B P Q : Binary64) : Binary32 :=
  let s := if resC f A B P Q (c64 wHalf) < cN 0 then false else true
  let A1 := if s then B else A
  let B1 := if s then A else B
  let V := if s then Q else P
  let W := if s then P else Q
  let n := bsF (fun c => decide (resC f A1 B1 V W (hvF c) < cN 0)) 5 1#32 0x80000000#32
  let z := wf ((n + 1#32) >>> 1)
  if s then rndF (cN 1 - extF z) else z

/-- The interval of the root, `K` wide. -/
def Inv (X : ℝ) (n K : ℕ) : Prop :=
  1 ≤ n ∧ n ≤ cap ∧ (n = 1 ∨ hv n * (1 - 3 / 2 / 2 ^ 26) ≤ X) ∧ (cap < n + K ∨ X ≤ hv (n + K) * (1 + 3 / 2 / 2 ^ 26))

section
variable {X : ℝ} {c : BitVec 32 → Bool}

theorem bs1_ok (hc : ∀ m : BitVec 32, 2 ≤ m.toNat → m.toNat ≤ cap →
      (c m = true → X ≤ hv m.toNat * (1 + 3 / 2 / 2 ^ 26)) ∧ (c m = false → hv m.toNat * (1 - 3 / 2 / 2 ^ 26) ≤ X))
    {n k : BitVec 32} {i : ℕ} (hi : i ≤ 31) (hk : k.toNat = 2 ^ i) (h : Inv X n.toNat (2 ^ (i + 1))) : Inv X (bs1 c n k).toNat (2 ^ i) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ki : 2 ^ i ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hi
  have k1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have e : (n + k).toNat = n.toNat + 2 ^ i := by
    rw [BitVec.toNat_add, hk]; unfold cap at h2; exact Nat.mod_eq_of_lt (by omega)
  have p : n.toNat + 2 ^ (i + 1) = n.toNat + 2 ^ i + 2 ^ i := by ring
  rw [p] at h4
  unfold bs1
  simp only
  by_cases c1 : (0x7e000000#32).ult (n + k) = true
  · rw [ite_eq_left c1]
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, e] at c1
    exact ⟨h1, h2, h3, .inl c1⟩
  · rw [ite_eq_right c1]
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, e] at c1
    have c1' : n.toNat + 2 ^ i ≤ cap := not_lt.1 c1
    have H := hc (n + k) (by omega) (by omega)
    rw [e] at H
    cases c2 : c (n + k)
    · rw [ite_eq_right (by decide), e]; exact ⟨by omega, c1', .inr (H.2 c2), h4⟩
    · rw [ite_eq_left rfl]; exact ⟨h1, h2, h3, .inr (H.1 c2)⟩

theorem bsF_ok (hc : ∀ m : BitVec 32, 2 ≤ m.toNat → m.toNat ≤ cap →
      (c m = true → X ≤ hv m.toNat * (1 + 3 / 2 / 2 ^ 26)) ∧ (c m = false → hv m.toNat * (1 - 3 / 2 / 2 ^ 26) ≤ X)) :
    ∀ (j : ℕ) {n k : BitVec 32} {i : ℕ}, i ≤ 31 → 2 ^ j ≤ i + 1 → k.toNat = 2 ^ i → Inv X n.toNat (2 ^ (i + 1)) →
      Inv X (bsF c j n k).toNat (2 ^ (i + 1 - 2 ^ j))
  | 0, n, k, i, hi, _, hk, h => bs1_ok hc hi hk h
  | j + 1, n, k, i, hi, hj, hk, h => by
    have p : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    have p1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h1 := bsF_ok hc j hi (by omega) hk h
    have := bsF_ok hc j (n := bsF c j n k) (k := k >>> (2 ^ j)) (i := i - 2 ^ j) (by omega) (by omega)
      (by rw [BitVec.toNat_ushiftRight, hk, Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by norm_num)])
      (by rw [show i - 2 ^ j + 1 = i + 1 - 2 ^ j by omega]; exact h1)
    rw [show i + 1 - 2 ^ (j + 1) = i - 2 ^ j + 1 - 2 ^ j by omega]
    exact this

theorem wf_val {w : BitVec 32} (h : w.toNat ≤ 0x3f000000) : F32.Fin32 (wf w) ∧ F32.val (wf w) = F32.wordVal w.toNat := by
  have f : F32.Fin32 (wf w) := F32.fin_of_word (by omega)
  refine ⟨f, ?_⟩
  have b : ExecFloat.Binary.toNatBits (wf w) = w.toNat := F32.bits_lt32 _ (by omega)
  rw [F32.val_eq_wordVal f (by rw [b]; omega), b]

/-- **The points.** -/
theorem hvF_ok {n : BitVec 32} (h1 : 2 ≤ n.toNat) (h : n.toNat ≤ cap) : Zp (hvF n) (hv n.toNat) := by
  obtain ⟨⟨m, e, g1, g2, g3⟩, lo, hi⟩ := hv_grid h1 h
  have e1 : (n >>> 1).toNat = n.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have e2 : ((n + 1#32) >>> 1).toNat = (n.toNat + 1) / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]; unfold cap at h
    rw [Nat.mod_eq_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]; rfl
  obtain ⟨f1, v1⟩ := wf_val (w := n >>> 1) (by rw [e1]; unfold cap at h; omega)
  obtain ⟨f2, v2⟩ := wf_val (w := (n + 1#32) >>> 1) (by rw [e2]; unfold cap at h; omega)
  obtain ⟨F1, V1⟩ := ext_spec f1
  obtain ⟨F2, V2⟩ := ext_spec f2
  rw [v1, e1] at V1
  rw [v2, e2] at V2
  have es : F32.wordVal (n.toNat / 2) + F32.wordVal ((n.toNat + 1) / 2) = 2 * hv n.toNat := by unfold hv; ring
  have p0 : 0 < hv n.toNat := lt_of_lt_of_le (by positivity) lo
  have fS := add_fin F1 F2 (big (by rw [V1, V2, es, abs_of_pos (by linarith only [p0])]; norm_num; linarith only [hi]))
  have g : ∀ d : ℤ, -1 ≤ d → OnGrid (m * 2 ^ (e + d)) := fun d hd => onGrid_of_int m _ (lt_of_le_of_lt g2 (by norm_num)) (by omega)
  have vS : val (extF (wf (n >>> 1)) + extF (wf ((n + 1#32) >>> 1))) = 2 * hv n.toNat := by
    rw [add_val fS, V1, V2, es]
    have := g 1 (by norm_num)
    rw [zpow_add₀ (by norm_num), ← mul_assoc, ← g1, zpow_one, mul_comm] at this
    exact roundAt_of_onGrid this
  obtain ⟨fh, vh⟩ := wHalf_val
  have fM := mul_fin fh fS (big (by rw [vh, vS, show (1 : ℝ) / 2 * (2 * hv n.toNat) = hv n.toNat by ring, abs_of_pos p0]; norm_num; linarith only [hi]))
  refine ⟨fM, ?_, ⟨m, e, g1, g2, g3⟩, lo, hi⟩
  have := g 0 (by norm_num)
  rw [add_zero, ← g1] at this
  unfold hvF
  rw [mul_val fM, vh, vS, show (1 : ℝ) / 2 * (2 * hv n.toNat) = hv n.toNat by ring]
  exact roundAt_of_onGrid this

theorem half_ok : Zp (c64 wHalf) (1 / 2) :=
  ⟨wHalf_val.1, wHalf_val.2, ⟨1, -1, by norm_num, by norm_num, by norm_num⟩, by norm_num, le_rfl⟩

variable {A B P Q : Binary64} {a b p : ℝ}

/-- **The slow path.** -/
theorem cold_ok (f : Bool) (hA : Ar A a) (hB : Ar B b) (hP : PIn P Q p) : Sol a b p (coldF f A B P Q) := by
  obtain ⟨X, r⟩ := Root.exists hA.pos hB.pos hP.p0 hP.p1
  refine ⟨X, r, ?_⟩
  -- the bisection for a root up to 1/2
  have key : ∀ {A B V W : Binary64} {a b p X : ℝ}, Ar A a → Ar B b → PIn V W p → Root a b p X → X ≤ 1 / 2 * (1 + 3 / 2 / 2 ^ 26) →
      let n := (bsF (fun c => decide (resC f A B V W (hvF c) < cN 0)) 5 1#32 0x80000000#32).toNat
      Inv X n 1 := fun {A B V W a b p X} hA hB hP r hX => by
    intro n
    refine bsF_ok (X := X) (fun m m1 m2 => ?_) 5 (i := 31) le_rfl (by norm_num) (by decide) ⟨le_rfl, by decide, .inl rfl, .inl (by decide)⟩
    obtain ⟨s1, s2⟩ := res_ok f (hvF_ok m1 m2) hA hB hP r
    exact ⟨fun h => s1 (of_decide_eq_true h), fun h => s2 (of_decide_eq_false h)⟩
  obtain ⟨s1, s2⟩ := res_ok f half_ok hA hB hP r
  -- the word of the result
  have wd : ∀ {n : BitVec 32} {Y : ℝ}, Inv Y n.toNat 1 → F32.Fin32 (wf ((n + 1#32) >>> 1)) ∧ F32.val (wf ((n + 1#32) >>> 1)) = F32.wordVal ((n.toNat + 1) / 2) ∧
      (n.toNat = cap → F32.wordVal ((n.toNat + 1) / 2) = 1 / 2) ∧ F32.wordVal ((n.toNat + 1) / 2) ≤ 1 / 2 ∧ 0 ≤ F32.wordVal ((n.toNat + 1) / 2) := fun {n Y} h => by
    have h2 := h.2.1
    have e2 : ((n + 1#32) >>> 1).toNat = (n.toNat + 1) / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]; unfold cap at h2
      rw [Nat.mod_eq_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]; rfl
    obtain ⟨f2, v2⟩ := wf_val (w := (n + 1#32) >>> 1) (by rw [e2]; unfold cap at h2; omega)
    have c : F32.wordVal 0x3f000000 = 1 / 2 := by unfold F32.wordVal F32.wordAbs32; norm_num
    refine ⟨f2, by rw [v2, e2], fun h => by rw [h]; exact c, ?_, ?_⟩
    · rw [← c]; exact F32.wordVal_le (by unfold cap at h2; omega)
    · have := F32.wordVal_le (Nat.zero_le ((n.toNat + 1) / 2)); refine le_trans (le_of_eq ?_) this; unfold F32.wordVal; norm_num
  unfold coldF
  simp only
  by_cases c : resC f A B P Q (c64 wHalf) < cN 0
  · rw [ite_eq_left c]
    simp only [Bool.false_eq_true, ite_false]
    have I := key hA hB hP r (s1 c)
    generalize bsF (fun c => decide (resC f A B P Q (hvF c) < cN 0)) 5 1#32 0x80000000#32 = n at *
    obtain ⟨w1, w2, w3, -, -⟩ := wd I
    refine ⟨w1, ?_⟩
    rw [w2, zpow_zero, one_mul]
    obtain ⟨i1, i2, i3, i4⟩ := I
    rcases eq_or_lt_of_le i2 with h | h
    · rw [w3 h]
      refine cap_ulp ?_ (s1 c)
      rw [h, hv_cap] at i3; exact i3.resolve_left (by decide)
    · exact (hv_ulp i1 h r.1 i3 (i4.resolve_left (by omega))).1
  · rw [ite_eq_right c]
    simp only [ite_true]
    have r' := r.symm hA.pos hB.pos
    have s3 := s2 c
    have I := key hB hA hP.symm r' (by linarith only [s3])
    generalize bsF (fun c => decide (resC f B A Q P (hvF c) < cN 0)) 5 1#32 0x80000000#32 = n at *
    obtain ⟨w1, w2, w3, w4, w5⟩ := wd I
    obtain ⟨F, E⟩ := ext_spec w1
    obtain ⟨f1, v1⟩ := cN_val (n := 1) (by norm_num)
    push_cast at v1
    set z := F32.wordVal ((n.toNat + 1) / 2) with hz
    rw [w2] at E
    have fy := sub_fin f1 F (big (by rw [v1, E, abs_of_pos (by linarith only [w4])]; norm_num; linarith only [w5]))
    have vy : val (cN 1 - extF (wf ((n + 1#32) >>> 1))) = Model.roundAt fmt (1 - z) := by rw [sub_val fy, v1, E]
    have ky : |val (cN 1 - extF (wf ((n + 1#32) >>> 1))) - (1 - z)| ≤ 1 / 2 ^ 52 := by
      rw [vy]
      have k := rn64 (1 - z)
      have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      rw [abs_of_pos (by linarith only [w4] : 0 < 1 - z)] at k
      generalize (1 : ℝ) / 2 ^ 1000 = t' at *
      norm_num at k t ⊢; linarith only [k, t, w5]
    have hy1 : z = 1 / 2 → val (cN 1 - extF (wf ((n + 1#32) >>> 1))) = 1 / 2 := fun h => by
      rw [vy, h, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact roundAt_of_onGrid (by have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num); norm_num at this ⊢; exact this)
    generalize cN 1 - extF (wf ((n + 1#32) >>> 1)) = y at *
    obtain ⟨g1, g2⟩ := rnd_spec fy (by
      have := (abs_le.1 ky)
      rw [abs_le]; norm_num at this ⊢; constructor <;> linarith only [this.1, this.2, w4, w5])
    refine ⟨g1, ?_⟩
    rw [g2, zpow_zero, one_mul]
    obtain ⟨i1, i2, i3, i4⟩ := I
    rcases eq_or_lt_of_le i2 with h | h
    · rw [hy1 (w3 h), F32.roundAt_of_onGrid (by have := F32.onGrid_of_int 1 (-1) (by norm_num) (by norm_num); norm_num at this ⊢; exact this)]
      rw [h, hv_cap] at i3
      have := i3.resolve_left (by decide)
      exact cap_ulp s3 (by linarith only [this])
    · have := compl_ulp ky hy1 i1 h r'.1 i3 (i4.resolve_left (by omega))
      rwa [sub_sub_cancel] at this
end

end Mathri.Special.BetaincInv.F32
