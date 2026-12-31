/-
The series `g = a·Σ_{k=1}^{25} c_k·x^k/(a+k)` of `Mathri.Special.BetaincReg.Small` in binary64 as a tree of quotients (`tree_near`),
with FMA or without. A node over neighbours `l` holds `Π p_k·d`, `Σ (Π_{j ≤ k} p_j)/(a+k)·d` and `d = Π (a+k)`, `p_k = (k-b)·x/k`; errors
are counted against the same sums of bounds of `|p_k|`, numbers that do not depend on `b` and `x`.
-/
module

public import Mathri.Special.BetaincInv.F32.SFn
public import Mathri.Special.BetaincReg.Small
import Mathri.Special.BetaincReg.F32.MaAb
import Mathri.Special.GammaInc.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32
open Mathri.Erf (dq)

/-- `Π p_k`, `Σ_k (Π_{j ≤ k} p_j)/(a+k)` and `Π (a+k)` over a list. -/
noncomputable def pL (p : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | k :: l => p k * pL p l
noncomputable def sL (p : ℕ → ℝ) (a : ℝ) : List ℕ → ℝ
  | [] => 0
  | k :: l => p k * (1 / (a + k) + sL p a l)
noncomputable def dL (a : ℝ) : List ℕ → ℝ
  | [] => 1
  | k :: l => (a + k) * dL a l

private theorem pL_append (p : ℕ → ℝ) (m : List ℕ) : ∀ l, pL p (l ++ m) = pL p l * pL p m
  | [] => by simp [pL]
  | k :: l => by rw [List.cons_append, pL, pL, pL_append p m l]; ring
private theorem sL_append (p : ℕ → ℝ) (a : ℝ) (m : List ℕ) : ∀ l, sL p a (l ++ m) = sL p a l + pL p l * sL p a m
  | [] => by simp [pL, sL]
  | k :: l => by rw [List.cons_append, sL, sL, pL, sL_append p a m l]; ring
private theorem dL_append (a : ℝ) (m : List ℕ) : ∀ l, dL a (l ++ m) = dL a l * dL a m
  | [] => by simp [dL]
  | k :: l => by rw [List.cons_append, dL, dL, dL_append a m l]; ring

/-- The bounds of `|p_k|`. -/
noncomputable def mvS (k : ℕ) : ℝ := if k ≤ 6 then 301 / 100 / k else 503 / 1000

private theorem mvS_bd {k : ℕ} (h : 1 ≤ k) : 1 / 2 ≤ mvS k ∧ mvS k ≤ 4 := by
  unfold mvS
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast h
  split
  · have k6 : (k : ℝ) ≤ 6 := by exact_mod_cast ‹k ≤ 6›
    constructor
    · rw [le_div_iff₀ (by linarith only [k1])]; linarith only [k6]
    · rw [div_le_iff₀ (by linarith only [k1])]; linarith only [k1]
  · norm_num

private theorem pL_bd : ∀ {l : List ℕ}, (∀ k ∈ l, 1 ≤ k ∧ k ≤ 25) → Bd l.length (2 * l.length) (pL mvS l)
  | [], _ => ⟨by norm_num [pL], by norm_num [pL]⟩
  | k :: l, h => by
    have ih := pL_bd (l := l) fun k hk => h k (List.mem_cons_of_mem _ hk)
    obtain ⟨m1, m2⟩ := mvS_bd (h k List.mem_cons_self).1
    have b : Bd 1 2 (mvS k) := ⟨by norm_num at m1 ⊢; exact m1, by norm_num at m2 ⊢; exact m2⟩
    exact (b.mul ih).mono (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega)

private theorem dL_bd {a : ℝ} (a0 : 0 < a) (a2 : a ≤ 2) : ∀ {l : List ℕ}, (∀ k ∈ l, 1 ≤ k ∧ k ≤ 25) → Bd 0 (5 * l.length) (dL a l)
  | [], _ => ⟨by norm_num [dL], by norm_num [dL]⟩
  | k :: l, h => by
    have ih := dL_bd a0 a2 (l := l) fun k hk => h k (List.mem_cons_of_mem _ hk)
    obtain ⟨k1, k2⟩ := h k List.mem_cons_self
    have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
    have k2' : (k : ℝ) ≤ 25 := by exact_mod_cast k2
    have b : Bd 0 5 (a + k) := ⟨by norm_num; linarith only [k1', a0], by norm_num; linarith only [k2', a2]⟩
    exact (b.mul ih).mono (by omega) (by rw [List.length_cons]; omega)

private theorem sL_bd {a : ℝ} (a0 : 0 < a) (a2 : a ≤ 2) : ∀ {l : List ℕ}, (∀ k ∈ l, 1 ≤ k ∧ k ≤ 25) → 0 ≤ sL mvS a l ∧ sL mvS a l ≤ 8 ^ l.length ∧
    (l ≠ [] → 1 / 2 ^ 6 ≤ sL mvS a l)
  | [], _ => ⟨by norm_num [sL], by norm_num [sL], fun h => absurd rfl h⟩
  | k :: l, h => by
    obtain ⟨i0, i1, -⟩ := sL_bd a0 a2 (l := l) fun k hk => h k (List.mem_cons_of_mem _ hk)
    obtain ⟨k1, k2⟩ := h k List.mem_cons_self
    obtain ⟨m1, m2⟩ := mvS_bd k1
    have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
    have k2' : (k : ℝ) ≤ 25 := by exact_mod_cast k2
    have q1 : 1 / 27 ≤ 1 / (a + k) := one_div_le_one_div_of_le (by linarith only [a0, k1']) (by linarith only [k2', a2])
    have q2 : 1 / (a + k) ≤ 1 := by rw [div_le_one (by linarith only [a0, k1'])]; linarith only [a0, k1']
    have e8 : (1 : ℝ) ≤ 8 ^ l.length := one_le_pow₀ (by norm_num)
    have lo : 1 / 2 ^ 6 ≤ sL mvS a (k :: l) := by
      rw [sL]
      exact le_trans (by norm_num) (mul_le_mul m1 (by linarith only [q1, i0] : 1 / 27 ≤ 1 / (a + k) + sL mvS a l) (by norm_num) (by linarith only [m1]))
    refine ⟨le_trans (by norm_num) lo, ?_, fun _ => lo⟩
    rw [sL, List.length_cons, pow_succ]
    refine (mul_le_mul m2 (by linarith only [q2, i1, e8] : 1 / (a + k) + sL mvS a l ≤ 2 * 8 ^ l.length) (by linarith only [q1, i0]) (by norm_num)).trans ?_
    linarith only

/-- What a node over `l` holds, with an error count `n`. -/
structure NdOK (n : ℕ) (T : Nd) (p : ℕ → ℝ) (a : ℝ) (l : List ℕ) : Prop where
  A : Ab n T.1 (pL p l * dL a l) (pL mvS l * dL a l)
  B : Ab n T.2.1 (sL p a l * dL a l) (sL mvS a l * dL a l)
  D : Nr n T.2.2 (dL a l)

private theorem jn_ok (f : Bool) {n m : ℕ} {S T : Nd} {p : ℕ → ℝ} {a : ℝ} {l r : List ℕ} (a0 : 0 < a) (a2 : a ≤ 2)
    (hS : NdOK n S p a l) (hT : NdOK m T p a r) (hl : ∀ k ∈ l, 1 ≤ k ∧ k ≤ 25) (hr : ∀ k ∈ r, 1 ≤ k ∧ k ≤ 25) (l0 : l ≠ []) (r0 : r ≠ [])
    (hn : l.length + r.length ≤ 25) (hc : n + m ≤ 1000) : NdOK (n + m + 2) (jnF f S T) p a (l ++ r) := by
  have pl := pL_bd hl
  have pr := pL_bd hr
  have dl := dL_bd a0 a2 hl
  have dr := dL_bd a0 a2 hr
  obtain ⟨-, sl1, sl0⟩ := sL_bd a0 a2 hl
  obtain ⟨-, sr1, sr0⟩ := sL_bd a0 a2 hr
  have e8 : ∀ n : ℕ, (8 : ℝ) ^ n = 2 ^ (3 * n) := fun n => by rw [pow_mul]; norm_num
  rw [e8] at sl1 sr1
  have sl : Bd 6 (3 * l.length) (sL mvS a l) := ⟨sl0 l0, sl1⟩
  have sr : Bd 6 (3 * r.length) (sL mvS a r) := ⟨sr0 r0, sr1⟩
  have a1' := pl.mul dl
  have a2' := pr.mul dr
  have b1 := sl.mul dl
  have b2 := sr.mul dr
  have M1 := hS.B.mul hT.D ((b1.mul dr).mid (by omega) (by omega)) (by omega)
  have q1 := (b1.mul dr)
  have q2 := (a1'.mul b2)
  have sum : Mid (pL mvS l * dL a l * (sL mvS a r * dL a r) + sL mvS a l * dL a l * dL a r) := by
    have t1 := (q1.mono (k := 50) (l := 700) (by omega) (by omega))
    have t2 := (q2.mono (k := 50) (l := 700) (by omega) (by omega))
    refine mid_of (n := 701) (by norm_num) ?_ ?_
    · have : (1 : ℝ) / 2 ^ 701 ≤ 1 / 2 ^ 50 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      linarith only [this, t1.1, t2.pos]
    · rw [pow_succ]; linarith only [t1.2, t2.2]
  refine ⟨?_, ?_, ?_⟩
  · have := (hS.A.mul hT.A ((a1'.mul a2').mid (by omega) (by omega)) (by omega)).mono (m := n + m + 2) (by omega) le_rfl
    rw [pL_append, pL_append, dL_append, mul_mul_mul_comm, mul_mul_mul_comm (pL mvS l)]
    exact this
  · have := ab_ma f hS.A hT.B M1 (q2.mid (by omega) (by omega)) sum le_rfl le_rfl (by omega)
    have e : ∀ s q t dl dr : ℝ, (s + q * t) * (dl * dr) = q * dl * (t * dr) + s * dl * dr := fun s q t dl dr => by ring
    rw [sL_append, sL_append, dL_append, e, e]
    exact this
  · have := (hS.D.mul hT.D ((dl.mul dr).mid (by omega) (by omega)) (by omega)).mono (m := n + m + 2) (by omega) le_rfl
    rw [dL_append]; exact this

private theorem wInv_ok : ∀ k < 26, 1 ≤ k → decodes (wInv.getD (k - 1) 0) (dq (wInv.getD (k - 1) 0)) = true ∧
    |dq (wInv.getD (k - 1) 0) - 1 / k| ≤ 1 / 2 ^ 52 * (1 / k) := by decide +kernel

/-- What is known of the arguments. -/
structure SAr (A B X : Binary64) (a b x : ℝ) : Prop where
  A : Fin64 A ∧ val A = a
  B : Fin64 B ∧ val B = b
  X : Nr 1 X x
  a0 : 1 / 2 ^ 149 ≤ a
  a2 : a ≤ 2
  b0 : 1 / 2 ^ 149 ≤ b
  x0 : 1 / 2 ^ 149 ≤ x
  x1 : x ≤ 1025 / 2048
  r : x * (a + b + 2) ≤ 3075 / 1024

namespace SAr
variable {A B X : Binary64} {a b x : ℝ}

theorem ap (h : SAr A B X a b x) : 0 < a := lt_of_lt_of_le (by positivity) h.a0
theorem bp (h : SAr A B X a b x) : 0 < b := lt_of_lt_of_le (by positivity) h.b0
theorem xp (h : SAr A B X a b x) : 0 < x := lt_of_lt_of_le (by positivity) h.x0
theorem bx (h : SAr A B X a b x) : b * x ≤ 3075 / 1024 := by
  have := mul_pos h.xp h.ap; linarith only [this, h.r, h.xp]
end SAr

variable {A B X : Binary64} {a b x : ℝ}

/-- The terms. -/
noncomputable def pS (b x : ℝ) (k : ℕ) : ℝ := (k - b) * (x * (1 / k))

private theorem lf_ok (h : SAr A B X a b x) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 25) : NdOK 7 (lfF A B X k) (pS b x) a [k] := by
  have xp := h.xp
  have b1 : b ≤ 2 ^ 151 := by
    have := mul_le_mul_of_nonneg_left h.x0 h.bp.le
    norm_num at this ⊢; linarith only [this, h.bx]
  obtain ⟨fc, vc⟩ := cN_spec (n := k) (by omega)
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have k1 : (k : ℝ) ≤ 25 := by exact_mod_cast h2
  have kp : (0 : ℝ) < k := by linarith only [k0]
  have m0 := abs_nonneg ((k : ℝ) - b)
  have mb : |(k : ℝ) - b| ≤ max (k : ℝ) b := by
    rw [abs_le]; constructor <;> linarith only [le_max_left (k : ℝ) b, le_max_right (k : ℝ) b, k0, h.bp]
  have t60 : (0 : ℝ) < 1 / 2 ^ 60 := by positivity
  have B2 : |(k : ℝ) - b| + 1 / 2 ^ 60 ≤ 2 ^ 152 := by
    rcases le_max_iff.1 mb with g | g <;> norm_num at b1 ⊢ <;> linarith only [g, k1, b1]
  have bd : Bd 60 152 (|(k : ℝ) - b| + 1 / 2 ^ 60) := ⟨by linarith only [m0], B2⟩
  have bx : Bd 149 0 x := ⟨h.x0, by rw [pow_zero]; linarith only [h.x1]⟩
  have F : Fin64 (cN k - B) := sub_fin fc h.B.1 (by
    rw [vc, h.B.2]
    have t : (2 : ℝ) ^ 152 ≤ 2 ^ (1023 : ℤ) := by
      rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [B2, t, t60])
  have S : Ab 1 (cN k - B) (k - b) (|(k : ℝ) - b| + 1 / 2 ^ 60) := by
    refine ⟨F, by linarith only [t60], ?_⟩
    rw [sub_val F, vc, h.B.2]
    have E := roundAt_err ((k : ℝ) - b)
    have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
    have η0 : η ≤ 1 / 2 ^ 53 * (1 / 2 ^ 60) := by norm_num [η]
    rw [u0] at E
    push_cast
    linarith only [E, η0, m0, t60]
  -- `1/k`
  obtain ⟨w1, w2⟩ := wInv_ok k (by omega) h1
  have ik : (0 : ℝ) < 1 / k := by positivity
  have I : Nr 1 (c64 (wInv.getD (k - 1) 0)) (1 / k) := by
    obtain ⟨f, v⟩ := of_decodes w1
    have w2' := (Rat.cast_le (K := ℝ)).2 w2
    refine ⟨f, (abs_of_pos ik).le, ?_⟩
    rw [v]; push_cast at w2' ⊢; exact w2'
  have bi : Bd 5 0 (1 / (k : ℝ)) := ⟨one_div_le_one_div_of_le kp (by norm_num; omega), by rw [pow_zero, div_le_one kp]; exact k0⟩
  have P1 := h.X.mul I ((bx.mul bi).mid (by norm_num) (by norm_num)) (by norm_num)
  have P2 := S.mul P1 ((bd.mul (bx.mul bi)).mid (by norm_num) (by norm_num)) (by norm_num)
  have mle : (|(k : ℝ) - b| + 1 / 2 ^ 60) * (x * (1 / k)) ≤ mvS k := by
    rw [mul_one_div, mul_div_assoc', div_le_iff₀ kp]
    have kx := mul_le_mul_of_nonneg_left h.x1 kp.le
    have : |(k : ℝ) - b| * x ≤ max (k * x) (b * x) := by
      rw [← max_mul_of_nonneg _ _ xp.le]; exact mul_le_mul_of_nonneg_right mb xp.le
    have e : (|(k : ℝ) - b| + 1 / 2 ^ 60) * x ≤ max (k * x) (b * x) + 1 / 2 ^ 60 := by
      rw [add_mul]; exact add_le_add this (mul_le_of_le_one_right t60.le (by linarith only [h.x1]))
    refine e.trans ?_
    unfold mvS
    split
    · have k6 : (k : ℝ) ≤ 6 := by exact_mod_cast ‹k ≤ 6›
      have : max (k * x) (b * x) ≤ 3075 / 1024 := max_le (by linarith only [kx, k6]) h.bx
      rw [div_mul_cancel₀ _ kp.ne']; norm_num; linarith only [this]
    · have k6 : (7 : ℝ) ≤ k := by exact_mod_cast (by omega : 7 ≤ k)
      have : max (k * x) (b * x) ≤ 1025 / 2048 * k := max_le (by linarith only [kx]) (by linarith only [h.bx, k6])
      norm_num; linarith only [this, k6]
  have P := P2.mono (m := 5) (by norm_num) mle
  obtain ⟨m1, m2⟩ := mvS_bd h1
  have bm : Bd 1 2 (mvS k) := ⟨by norm_num at m1 ⊢; exact m1, by norm_num at m2 ⊢; exact m2⟩
  have hA : Nr 0 A a := by have := Nr.exact h.A.1 (by rw [h.A.2]; exact h.ap.le) 0; rwa [h.A.2] at this
  have bD : Bd 0 5 (a + k) := ⟨by norm_num; linarith only [k0, h.ap], by norm_num; linarith only [k1, h.a2]⟩
  have D := hA.add (cN_nr (n := k) (by omega) 0) (bD.mid (by norm_num) (by norm_num)) (by norm_num)
  have dp := bD.pos
  refine ⟨?_, ?_, ?_⟩
  · have := P.mul D ((bm.mul bD).mid (by norm_num) (by norm_num)) (by norm_num)
    simpa only [pL, dL, mul_one, lfF, pS] using this
  · have := P.mono (m := 7) (by norm_num) le_rfl
    have e : ∀ q : ℝ, q * (1 / (a + k) + 0) * ((a + k) * 1) = q := fun q => by field_simp; ring
    simp only [sL, dL, e]; exact this
  · simp only [dL, mul_one]; exact D.mono (by norm_num) le_rfl

private theorem rng {k n : ℕ} (h1 : 1 ≤ k) (h2 : k + n ≤ 26) : ∀ j ∈ List.range' k n, 1 ≤ j ∧ j ≤ 25 := fun j hj => by
  rw [List.mem_range'_1] at hj; omega

private theorem jr_ok (f : Bool) (h : SAr A B X a b x) {n m k i j : ℕ} {S T : Nd} (hS : NdOK n S (pS b x) a (List.range' k i))
    (hT : NdOK m T (pS b x) a (List.range' (k + i) j)) (k1 : 1 ≤ k) (i0 : i ≠ 0) (j0 : j ≠ 0) (hk : k + (i + j) ≤ 26) (hc : n + m ≤ 1000) :
    NdOK (n + m + 2) (jnF f S T) (pS b x) a (List.range' k (i + j)) := by
  have := jn_ok f h.ap h.a2 hS hT (rng k1 (by omega)) (rng (by omega) (by omega)) (by simpa using i0) (by simpa using j0)
    (by simp only [List.length_range']; omega) hc
  rwa [List.range'_append_1] at this

private theorem j2_ok (f : Bool) (h : SAr A B X a b x) {k : ℕ} (k1 : 1 ≤ k) (hk : k ≤ 24) : NdOK 16 (j2F f A B X k) (pS b x) a (List.range' k 2) :=
  jr_ok f h (i := 1) (j := 1) (lf_ok h k1 (by omega)) (lf_ok h (by omega) (by omega)) k1 (by norm_num) (by norm_num) (by omega) (by norm_num)
private theorem j4_ok (f : Bool) (h : SAr A B X a b x) {k : ℕ} (k1 : 1 ≤ k) (hk : k ≤ 22) : NdOK 34 (j4F f A B X k) (pS b x) a (List.range' k 4) :=
  jr_ok f h (i := 2) (j := 2) (j2_ok f h k1 (by omega)) (j2_ok f h (by omega) (by omega)) k1 (by norm_num) (by norm_num) (by omega) (by norm_num)
private theorem j8_ok (f : Bool) (h : SAr A B X a b x) {k : ℕ} (k1 : 1 ≤ k) (hk : k ≤ 18) : NdOK 70 (j8F f A B X k) (pS b x) a (List.range' k 8) :=
  jr_ok f h (i := 4) (j := 4) (j4_ok f h k1 (by omega)) (j4_ok f h (by omega) (by omega)) k1 (by norm_num) (by norm_num) (by omega) (by norm_num)

/-- The terms are those of the series. -/
private theorem pL_eq (b x : ℝ) : ∀ n, pL (pS b x) (List.range' 1 n) = cb b n * x ^ n
  | 0 => by simp [pL, cb]
  | n + 1 => by
    have n0 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [List.range'_1_concat, pL_append, pL_eq b x n, cb, pow_succ, pL, pL, pS, add_comm 1 n]; push_cast; field_simp
private theorem sL_eq {a : ℝ} (ha : 0 < a) (b x : ℝ) : ∀ n, sL (pS b x) a (List.range' 1 n) = ib a b x (n + 1) - 1 / a
  | 0 => by simp [sL, ib, cb]
  | n + 1 => by
    have e := pL_eq b x (n + 1)
    rw [List.range'_1_concat, pL_append, pL, pL, mul_one] at e
    rw [List.range'_1_concat, sL_append, sL_eq ha b x n, sL, sL, add_zero, ← mul_assoc, e,
      show ib a b x (n + 1 + 1) = ib a b x (n + 1) + cb b (n + 1) * x ^ (n + 1) / (a + (n + 1 : ℕ)) from rfl, add_comm 1 n]; ring

private theorem sL_mono {a : ℝ} (ha : 0 < a) : ∀ {l : List ℕ}, (∀ k ∈ l, 1 ≤ k ∧ k ≤ 25) → 0 ≤ sL mvS a l ∧ sL mvS a l ≤ sL mvS 0 l
  | [], _ => ⟨le_rfl, le_rfl⟩
  | k :: l, h => by
    obtain ⟨i0, i1⟩ := sL_mono ha (l := l) fun k hk => h k (List.mem_cons_of_mem _ hk)
    have k1 := (h k List.mem_cons_self).1
    have m1 := (mvS_bd k1).1
    have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
    have q1 : 0 < 1 / (a + k) := one_div_pos.2 (by linarith only [ha, k1'])
    have q2 : 1 / (a + k) ≤ 1 / (0 + k) := one_div_le_one_div_of_le (by linarith only [k1']) (by linarith only [ha])
    exact ⟨mul_nonneg (by linarith only [m1]) (by linarith only [q1, i0]), mul_le_mul_of_nonneg_left (by linarith only [q2, i1]) (by linarith only [m1])⟩

private theorem mv_sum : sL mvS 0 (List.range' 1 25) ≤ 9 := by
  norm_num [sL, mvS, List.range']

/-- **The sum.** -/
theorem tree_near (f : Bool) (h : SAr A B X a b x) : Ab 460 (treeF f A B X) (a * ib a b x 26 - 1) (9 * a) := by
  have ap := h.ap
  have T1 := jr_ok f h (i := 8) (j := 8) (j8_ok f h (k := 1) le_rfl (by norm_num)) (j8_ok f h (k := 9) (by norm_num) (by norm_num)) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have T2 := jr_ok f h (i := 8) (j := 1) (j8_ok f h (k := 17) (by norm_num) (by norm_num)) (lf_ok h (k := 25) (by norm_num) le_rfl) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have T := jr_ok f h (i := 16) (j := 9) T1 T2 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have R := rng (k := 1) (n := 25) le_rfl (by norm_num)
  have dl := dL_bd ap h.a2 R
  obtain ⟨-, s1, s0⟩ := sL_bd ap h.a2 R
  have sb : Bd 6 75 (sL mvS a (List.range' 1 25)) := ⟨s0 (by simp), s1.trans (by rw [List.length_range']; norm_num)⟩
  have Q := T.B.div T.D dl.pos (by rw [mul_div_cancel_right₀ _ dl.pos.ne']; exact sb.mid (by norm_num) (by norm_num)) (by norm_num)
  rw [mul_div_cancel_right₀ _ dl.pos.ne', mul_div_cancel_right₀ _ dl.pos.ne', sL_eq ap] at Q
  have Q2 := Q.mono le_rfl ((sL_mono ap R).2.trans mv_sum)
  have hA : Nr 0 A a := by have := Nr.exact h.A.1 (by rw [h.A.2]; exact ap.le) 0; rwa [h.A.2] at this
  have := hA.mul Q2 (Bd.mid (i := 149) (j := 5) ⟨by linarith only [h.a0, ap], by norm_num; linarith only [h.a2]⟩ (by norm_num) (by norm_num)) (by norm_num)
  rw [show a * (ib a b x (25 + 1) - 1 / a) = a * ib a b x 26 - 1 by field_simp] at this
  exact this.mono (by norm_num) (by rw [mul_comm])

end Mathri.Special.BetaincInv.F32
