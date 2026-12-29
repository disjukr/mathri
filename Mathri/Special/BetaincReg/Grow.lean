/-
**How rounding errors grow in the recurrence** of the fraction. With relative errors in `β_n` and `α_n`, `p_n` and `q_n` are off by a
multiple of `p̂_n` and `q̂_n`, which satisfy the recurrence with `α̂_n ≥ |α_n|`: `b + n` for `b - n` (`rg 1`). On a box and for all
`x ≤ x0`, `p̂₁₄ ≤ 2^11·p₁₄` and `q̂₁₄ ≤ 2^11·q₁₄`, and the terms of `β_n` add up to at most `2·β_n` in absolute value (`grow_box`). The kernel
checks polynomials in `u`, `v` and `s`, `x = x0/(1+s)`, as in `Mathri.Special.BetaincReg.Check`.
-/
module

public import Mathri.Special.BetaincReg.Boxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BetaincReg

open Mathri.Poly (forceN forceN_eq)

/-- `α_n` with `b + σ·n` for `b - n`. -/
noncomputable def ag (σ : ℤ) (a b x n : ℝ) : ℝ := (a + (n - 1)) * (a + b + (n - 1)) * n * (b + σ * n) * x ^ 2 / (a + 2 * n - 1) ^ 2

noncomputable def rg (σ : ℤ) (a b x y0 y1 : ℝ) : ℕ → ℝ
  | 0 => y0
  | 1 => y1
  | n + 2 => bt a b x (n + 1) * rg σ a b x y0 y1 (n + 1) + ag σ a b x (n + 1) * rg σ a b x y0 y1 n

theorem rg_neg (a b x y0 y1 : ℝ) : ∀ n, rg (-1) a b x y0 y1 n = rc a b x y0 y1 n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [rg, rc, rg_neg a b x y0 y1 n, rg_neg a b x y0 y1 (n + 1)]
    have : ag (-1) a b x (n + 1) = al a b x (n + 1) := by unfold ag al; push_cast; ring
    rw [this]

/-- The terms of `β_n` in absolute value. -/
noncomputable def bta (a b x n : ℝ) : ℝ :=
  n + |n * (b - n) * x / (a + 2 * n - 1)| + (a + n) / (a + 2 * n + 1) * (|a - (a + b) * x| + 1 + n * (2 - x))

/-! The numbers: `β` with `g·λ` and `f·(b-n)`, `α` without its factor `b + σ·n`. -/

def beP (b : Box) (f g : ℤ) (n : ℕ) : Pk :=
  addP (mulP (smulP (n + 1) (mulP b.K b.Z)) (mulP (lk b.A b.K (2 * n + 1)) (lk b.A b.K (2 * n + 3))))
    (addP (smulP f (mulP (mulP (smulP (n + 1) (lk b.B b.K (-(n + 1)))) b.X) (mulP b.K (lk b.A b.K (2 * n + 3)))))
      (mulP (mulP (lk b.A b.K (n + 1)) (lk b.A b.K (2 * n + 1)))
        (addP (smulP g (addP (mulP b.A b.Z) (smulP (-1) (mulP (addP b.A b.B) b.X))))
          (addP (mulP b.K b.Z) (smulP (n + 1) (addP (smulP 2 (mulP b.K b.Z)) (smulP (-1) (mulP b.K b.X))))))))

def alP (b : Box) (n : ℕ) : Pk :=
  smulP (n + 1) (mulP (mulP (mulP (lk b.A b.K n) (lk (addP b.A b.B) b.K n)) (mulP b.X b.X))
    (mulP b.K (mulP (lk b.A b.K (2 * n + 3)) (bif Nat.beq n 0 then cP 1 else lk b.A b.K (2 * n - 1)))))

noncomputable def beR (A B K X Z : ℝ) (f g : ℤ) (n : ℕ) : ℝ :=
  (n + 1) * (K * Z) * ((A + (2 * n + 1) * K) * (A + (2 * n + 3) * K)) +
    (f * ((n + 1) * (B - (n + 1) * K) * X * (K * (A + (2 * n + 3) * K))) +
      (A + (n + 1) * K) * (A + (2 * n + 1) * K) *
        (g * (A * Z - (A + B) * X) + (K * Z + (n + 1) * (2 * (K * Z) - K * X))))

noncomputable def alR (A B K X : ℝ) (n : ℕ) : ℝ :=
  (n + 1) * ((A + n * K) * (A + B + n * K) * (X * X) * (K * ((A + (2 * n + 3) * K) * (if n = 0 then 1 else A + (2 * n - 1) * K))))

/-- The recurrence of the numbers. -/
noncomputable def rR (σ : ℤ) (A B K X Z y0 y1 : ℝ) : ℕ → ℝ
  | 0 => y0
  | 1 => y1
  | n + 2 => beR A B K X Z 1 1 n * rR σ A B K X Z y0 y1 (n + 1) + alR A B K X n * (B + σ * (n + 1) * K) * rR σ A B K X Z y0 y1 n

theorem rR_zero (σ : ℤ) (A B K X Z y0 y1 : ℝ) : rR σ A B K X Z y0 y1 0 = y0 := rfl
theorem rR_one (σ : ℤ) (A B K X Z y0 y1 : ℝ) : rR σ A B K X Z y0 y1 1 = y1 := rfl
theorem rR_succ (σ : ℤ) (A B K X Z y0 y1 : ℝ) (n : ℕ) : rR σ A B K X Z y0 y1 (n + 2) =
    beR A B K X Z 1 1 n * rR σ A B K X Z y0 y1 (n + 1) + alR A B K X n * (B + σ * (n + 1) * K) * rR σ A B K X Z y0 y1 n := rfl

/-- What the numbers have as a factor. -/
noncomputable def os (a K Z : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => os a K Z n * (K * Z * (if n = 0 then 1 else (a + (2 * n - 1)) * K) * ((a + (2 * n + 1)) * K))

/-- Two steps of `q`, `q̂`, `p`, `p̂`, and `q̂` from `1 - λ`. -/
structure St where
  a0 : Pk
  a1 : Pk
  b0 : Pk
  b1 : Pk
  c0 : Pk
  c1 : Pk
  d0 : Pk
  d1 : Pk
  e0 : Pk
  e1 : Pk

def runP {α : Type} (b : Box) : ℕ → (St → α) → α
  | 0, k =>
    forceP (mulP b.A (addP (addP (mulP b.A b.Z) (smulP (-1) (mulP (addP b.A b.B) b.X))) (mulP b.K b.Z))) fun q =>
      forceP (mulP (mulP b.K b.Z) (addP b.A b.K)) fun p =>
        forceP (mulP b.A (addP (smulP (-1) (addP (mulP b.A b.Z) (smulP (-1) (mulP (addP b.A b.B) b.X)))) (mulP b.K b.Z))) fun e =>
          k ⟨cP 1, q, cP 1, q, cP 0, p, cP 0, p, cP 1, e⟩
  | n + 1, k => runP b n fun S =>
    forceP (beP b 1 1 n) fun be => forceP (alP b n) fun h =>
      forceP (mulP h (lk b.B b.K (-(n + 1)))) fun h1 => forceP (mulP h (lk b.B b.K (n + 1))) fun h2 =>
        forceP (addP (mulP be S.a1) (mulP h1 S.a0)) fun a => forceP (addP (mulP be S.b1) (mulP h2 S.b0)) fun b' =>
          forceP (addP (mulP be S.c1) (mulP h1 S.c0)) fun c => forceP (addP (mulP be S.d1) (mulP h2 S.d0)) fun d =>
            forceP (addP (mulP be S.e1) (mulP h2 S.e0)) fun e => k ⟨S.a1, a, S.b1, b', S.c1, c, S.d1, d, S.e1, e⟩

/-- The box with `x0/(1+s)`. -/
def BE.bos (q : BE) (B D E : ℕ) : Box :=
  ⟨q.A.p B D, q.B.p B D, q.K.p B D, q.X.p B D, mulP (q.Z.p B D) (addP (cP 1) (sP B D E))⟩

/-- `nnP` with `2·H` digits, in two halves: the kernel's numbers stay below `2^(2^24)`. -/
def nnH (B D E H : ℕ) (P : Pk) : Bool := forceP P fun P =>
  Nat.blt P.d D && Nat.blt P.e E && Nat.blt P.m (2 ^ (B - 1)) &&
    match P.z with
    | .negSucc _ => false
    | .ofNat N => forceN (B * H) fun K => forceN (2 ^ K) fun W => forceN (mask B H) fun M =>
      forceN (Nat.div N W) fun h => Nat.blt h W && Nat.beq (Nat.land h M) 0 && Nat.beq (Nat.land (Nat.mod N W) M) 0

def BE.grow (q : BE) (B D E : ℕ) : Bool := forceB (q.bos B D E) fun b => runP b 13 fun S =>
  (nnH B D E (D * E * 8) (addP (smulP 2048 S.a1) (smulP (-1) S.b1)) && nnH B D E (D * E * 8) (addP (smulP 2048 S.c1) (smulP (-1) S.d1))) &&
    nnH B D E (D * E * 8) (addP (smulP 2048 S.a1) (smulP (-1) S.e1))

def BE.beta (q : BE) (B D E : ℕ) : Bool := forceB (q.bos B D E) fun b => (List.range 13).all fun n =>
  nnP B D E (D * E * E) (beP b 1 1 n) && nnP B D E (D * E * E) (beP b 1 3 n) && nnP B D E (D * E * E) (beP b 3 1 n) &&
    nnP B D E (D * E * E) (beP b 3 3 n)

section
private theorem mask_succ {B : ℕ} (hB : 0 < B) (T : ℕ) : mask B (T + 1) = 2 ^ B * mask B T + 2 ^ (B - 1) := by
  have h1 : 2 ≤ 2 ^ B := by simpa using Nat.pow_le_pow_right (n := 2) two_pos hB
  obtain ⟨k, hk⟩ : 2 ^ B - 1 ∣ 2 ^ (B * T) - 1 := by simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (2 ^ B) 1 T
  have h0 : 1 ≤ 2 ^ (B * T) := Nat.one_le_two_pow
  have h2 : 2 ^ (B * (T + 1)) - 1 = (2 ^ B - 1) * (2 ^ B * k + 1) := by
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ B = c + 1 := ⟨2 ^ B - 1, by omega⟩
    have hk' : 2 ^ (B * T) = c * k + 1 := by rw [hc, Nat.add_sub_cancel] at hk; omega
    rw [Nat.mul_succ, pow_add, hk', hc, Nat.add_sub_cancel, show (c * k + 1) * (c + 1) = c * ((c + 1) * k + 1) + 1 by ring, Nat.add_sub_cancel]
  have p : 0 < 2 ^ B - 1 := by omega
  unfold mask
  rw [h2, hk, Nat.mul_div_cancel_left _ p, Nat.mul_div_cancel_left _ p]; ring

private theorem mask_lt {B : ℕ} (hB : 0 < B) : ∀ T, mask B T < 2 ^ (B * T)
  | 0 => by simp [mask]
  | T + 1 => by
    have h := mask_lt hB T
    have h1 : 2 ^ (B - 1) < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [mask_succ hB, Nat.mul_succ, pow_add]
    calc 2 ^ B * mask B T + 2 ^ (B - 1) < 2 ^ B * mask B T + 2 ^ B := by omega
      _ = 2 ^ B * (mask B T + 1) := by ring
      _ ≤ 2 ^ B * 2 ^ (B * T) := Nat.mul_le_mul_left _ h
      _ = _ := by ring

private theorem mask_add {B : ℕ} (hB : 0 < B) (m : ℕ) : ∀ n, mask B (m + n) = 2 ^ (B * n) * mask B m + mask B n
  | 0 => by simp [mask]
  | n + 1 => by rw [← add_assoc, mask_succ hB, mask_add hB m n, mask_succ hB n, Nat.mul_succ, pow_add]; ring

private theorem land_split {K h l M : ℕ} (hl : l < 2 ^ K) (hM : M < 2 ^ K) (h1 : Nat.land h M = 0) (h2 : Nat.land l M = 0) :
    Nat.land (2 ^ K * h + l) (2 ^ K * M + M) = 0 := by
  change (2 ^ K * h + l) &&& (2 ^ K * M + M) = 0
  change h &&& M = 0 at h1
  change l &&& M = 0 at h2
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hl, Nat.testBit_two_pow_mul_add _ hM, Nat.zero_testBit]
  split
  · rw [← Nat.testBit_and, h2, Nat.zero_testBit]
  · rw [← Nat.testBit_and, h1, Nat.zero_testBit]

theorem nnH_nnP {B D E H : ℕ} {P : Pk} (hB : 0 < B) (h : nnH B D E H P = true) : nnP B D E (H + H) P = true := by
  unfold nnH at h
  unfold nnP
  rw [forceP_eq] at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h := h.2
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i N hz
    rw [hz]
    simp only [forceN_eq, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨a1, a2⟩, a3⟩ := h
    have a1 : N / 2 ^ (B * H) < 2 ^ (B * H) := Nat.le_of_ble_eq_true a1
    have a2 : Nat.land (N / 2 ^ (B * H)) (mask B H) = 0 := Nat.eq_of_beq_eq_true a2
    have a3 : Nat.land (N % 2 ^ (B * H)) (mask B H) = 0 := Nat.eq_of_beq_eq_true a3
    have p : 0 < 2 ^ (B * H) := by positivity
    have e : 2 ^ (B * H) * (N / 2 ^ (B * H)) + N % 2 ^ (B * H) = N := Nat.div_add_mod N _
    have l := Nat.mod_lt N p
    constructor
    · refine Nat.ble_eq_true_of_le (Nat.succ_le_of_lt ?_)
      rw [mul_add, pow_add]
      calc N = 2 ^ (B * H) * (N / 2 ^ (B * H)) + N % 2 ^ (B * H) := e.symm
        _ < 2 ^ (B * H) * (N / 2 ^ (B * H)) + 2 ^ (B * H) := by omega
        _ = 2 ^ (B * H) * (N / 2 ^ (B * H) + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ a1
    · have k := land_split l (mask_lt hB H) a2 a3
      rw [e, ← mask_add hB] at k
      rw [k]; rfl
end

section
variable {B' D E : ℕ} {A B K X Z : ℝ → ℝ → ℝ → ℝ} {b : Box}

private structure BoxOK (B' D E : ℕ) (A B K X Z : ℝ → ℝ → ℝ → ℝ) (b : Box) : Prop where
  A : IsP B' D E A b.A
  B : IsP B' D E B b.B
  K : IsP B' D E K b.K
  X : IsP B' D E X b.X
  Z : IsP B' D E Z b.Z

private theorem lk_ok' {P Q : ℝ → ℝ → ℝ → ℝ} {p k : Pk} (h : IsP B' D E P p) (h' : IsP B' D E Q k) (c : ℤ) :
    IsP B' D E (fun u v s => P u v s + c * Q u v s) (lk p k c) := addP_ok h (smulP_ok c h')

private theorem beP_ok (h : BoxOK B' D E A B K X Z b) (f g : ℤ) (n : ℕ) :
    IsP B' D E (fun u v s => beR (A u v s) (B u v s) (K u v s) (X u v s) (Z u v s) f g n) (beP b f g n) := by
  have kz := mulP_ok h.K h.Z
  have k := fun i : ℤ => lk_ok' h.A h.K i
  refine (addP_ok (mulP_ok (smulP_ok _ kz) (mulP_ok (k _) (k _))) (addP_ok (smulP_ok f (mulP_ok (mulP_ok (smulP_ok _ (lk_ok' h.B h.K _)) h.X)
    (mulP_ok h.K (k _)))) (mulP_ok (mulP_ok (k _) (k _)) (addP_ok (smulP_ok g (addP_ok (mulP_ok h.A h.Z)
      (smulP_ok (-1) (mulP_ok (addP_ok h.A h.B) h.X)))) (addP_ok kz (smulP_ok _ (addP_ok (smulP_ok 2 kz) (smulP_ok (-1) (mulP_ok h.K h.X))))))))).congr
      fun u v s => ?_
  unfold beR; push_cast; ring

private theorem alP_ok (h : BoxOK B' D E A B K X Z b) (n : ℕ) :
    IsP B' D E (fun u v s => alR (A u v s) (B u v s) (K u v s) (X u v s) n) (alP b n) := by
  have k := fun i : ℤ => lk_ok' h.A h.K i
  have l : IsP B' D E (fun u v s => if n = 0 then 1 else A u v s + (2 * n - 1) * K u v s) (bif Nat.beq n 0 then cP 1 else lk b.A b.K (2 * n - 1)) := by
    cases n with
    | zero => exact (cP_ok 1).congr fun u v s => by simp
    | succ n => exact (k _).congr fun u v s => by push_cast; simp
  refine (smulP_ok _ (mulP_ok (mulP_ok (mulP_ok (k _) (lk_ok' (addP_ok h.A h.B) h.K _)) (mulP_ok h.X h.X)) (mulP_ok h.K (mulP_ok (k _) l)))).congr
    fun u v s => ?_
  unfold alR; push_cast; ring

private noncomputable def sR (A B K X Z : ℝ → ℝ → ℝ → ℝ) (σ : ℤ) (y0 : ℝ) (y1 : ℝ → ℝ → ℝ → ℝ) (n : ℕ) (u v s : ℝ) : ℝ :=
  rR σ (A u v s) (B u v s) (K u v s) (X u v s) (Z u v s) y0 (y1 u v s) n

private noncomputable def q0 (A B K X Z : ℝ → ℝ → ℝ → ℝ) (u v s : ℝ) : ℝ :=
  A u v s * (A u v s * Z u v s - (A u v s + B u v s) * X u v s + K u v s * Z u v s)
private noncomputable def q0' (A B K X Z : ℝ → ℝ → ℝ → ℝ) (u v s : ℝ) : ℝ :=
  A u v s * (-(A u v s * Z u v s - (A u v s + B u v s) * X u v s) + K u v s * Z u v s)
private noncomputable def p0 (A K Z : ℝ → ℝ → ℝ → ℝ) (u v s : ℝ) : ℝ := K u v s * Z u v s * (A u v s + K u v s)

private structure Sok (B' D E : ℕ) (A B K X Z : ℝ → ℝ → ℝ → ℝ) (n : ℕ) (S : St) : Prop where
  a0 : IsP B' D E (sR A B K X Z (-1) 1 (q0 A B K X Z) n) S.a0
  a1 : IsP B' D E (sR A B K X Z (-1) 1 (q0 A B K X Z) (n + 1)) S.a1
  b0 : IsP B' D E (sR A B K X Z 1 1 (q0 A B K X Z) n) S.b0
  b1 : IsP B' D E (sR A B K X Z 1 1 (q0 A B K X Z) (n + 1)) S.b1
  c0 : IsP B' D E (sR A B K X Z (-1) 0 (p0 A K Z) n) S.c0
  c1 : IsP B' D E (sR A B K X Z (-1) 0 (p0 A K Z) (n + 1)) S.c1
  d0 : IsP B' D E (sR A B K X Z 1 0 (p0 A K Z) n) S.d0
  d1 : IsP B' D E (sR A B K X Z 1 0 (p0 A K Z) (n + 1)) S.d1
  e0 : IsP B' D E (sR A B K X Z 1 1 (q0' A B K X Z) n) S.e0
  e1 : IsP B' D E (sR A B K X Z 1 1 (q0' A B K X Z) (n + 1)) S.e1

private theorem runP_ok (h : BoxOK B' D E A B K X Z b) : ∀ (n : ℕ), ∃ S, Sok B' D E A B K X Z n S ∧ ∀ {α : Type} (k : St → α), runP b n k = k S
  | 0 => by
    have kz := mulP_ok h.K h.Z
    have q := (mulP_ok h.A (addP_ok (addP_ok (mulP_ok h.A h.Z) (smulP_ok (-1) (mulP_ok (addP_ok h.A h.B) h.X))) kz)).congr
      (g := q0 A B K X Z) fun u v s => by unfold q0; push_cast; ring
    have q' := (mulP_ok h.A (addP_ok (smulP_ok (-1) (addP_ok (mulP_ok h.A h.Z) (smulP_ok (-1) (mulP_ok (addP_ok h.A h.B) h.X)))) kz)).congr
      (g := q0' A B K X Z) fun u v s => by unfold q0'; push_cast; ring
    have p := mulP_ok kz (addP_ok h.A h.K)
    have w : ∀ {σ : ℤ} {y0 : ℝ} {y1 P}, IsP B' D E y1 P → IsP B' D E (sR A B K X Z σ y0 y1 (0 + 1)) P := fun h =>
      h.congr fun u v s => (rR_one ..).symm
    have o : ∀ σ y1, IsP B' D E (sR A B K X Z σ 1 y1 0) (cP 1) := fun σ y1 => (cP_ok 1).congr fun u v s => by rw [sR, rR_zero]; simp
    have z : ∀ σ y1, IsP B' D E (sR A B K X Z σ 0 y1 0) (cP 0) := fun σ y1 => (cP_ok 0).congr fun u v s => by rw [sR, rR_zero]; simp
    refine ⟨⟨cP 1, mulP b.A (addP (addP (mulP b.A b.Z) (smulP (-1) (mulP (addP b.A b.B) b.X))) (mulP b.K b.Z)), cP 1,
      mulP b.A (addP (addP (mulP b.A b.Z) (smulP (-1) (mulP (addP b.A b.B) b.X))) (mulP b.K b.Z)), cP 0, mulP (mulP b.K b.Z) (addP b.A b.K), cP 0,
      mulP (mulP b.K b.Z) (addP b.A b.K), cP 1,
      mulP b.A (addP (smulP (-1) (addP (mulP b.A b.Z) (smulP (-1) (mulP (addP b.A b.B) b.X)))) (mulP b.K b.Z))⟩,
      ⟨o _ _, w q, o _ _, w q, z _ _, w p, z _ _, w p, o _ _, w q'⟩, fun k => by simp only [runP, forceP_eq]⟩
  | n + 1 => by
    obtain ⟨S, ⟨a0, a1, b0, b1, c0, c1, d0, d1, e0, e1⟩, e⟩ := runP_ok h n
    have be := beP_ok h 1 1 n
    have al := alP_ok h n
    have l1 := (mulP_ok al (lk_ok' h.B h.K (-(n + 1)))).congr
      (g := fun u v s => alR (A u v s) (B u v s) (K u v s) (X u v s) n * (B u v s + (-1 : ℤ) * (n + 1) * K u v s)) fun u v s => by push_cast; ring
    have l2 := (mulP_ok al (lk_ok' h.B h.K (n + 1))).congr
      (g := fun u v s => alR (A u v s) (B u v s) (K u v s) (X u v s) n * (B u v s + (1 : ℤ) * (n + 1) * K u v s)) fun u v s => by push_cast; ring
    refine ⟨⟨S.a1, addP (mulP (beP b 1 1 n) S.a1) (mulP (mulP (alP b n) (lk b.B b.K (-(n + 1)))) S.a0),
      S.b1, addP (mulP (beP b 1 1 n) S.b1) (mulP (mulP (alP b n) (lk b.B b.K (n + 1))) S.b0),
      S.c1, addP (mulP (beP b 1 1 n) S.c1) (mulP (mulP (alP b n) (lk b.B b.K (-(n + 1)))) S.c0),
      S.d1, addP (mulP (beP b 1 1 n) S.d1) (mulP (mulP (alP b n) (lk b.B b.K (n + 1))) S.d0),
      S.e1, addP (mulP (beP b 1 1 n) S.e1) (mulP (mulP (alP b n) (lk b.B b.K (n + 1))) S.e0)⟩, ⟨a1, (addP_ok (mulP_ok be a1) (mulP_ok l1 a0)).congr fun u v s => (rR_succ ..).symm,
      b1, (addP_ok (mulP_ok be b1) (mulP_ok l2 b0)).congr fun u v s => (rR_succ ..).symm,
      c1, (addP_ok (mulP_ok be c1) (mulP_ok l1 c0)).congr fun u v s => (rR_succ ..).symm,
      d1, (addP_ok (mulP_ok be d1) (mulP_ok l2 d0)).congr fun u v s => (rR_succ ..).symm,
      e1, (addP_ok (mulP_ok be e1) (mulP_ok l2 e0)).congr fun u v s => (rR_succ ..).symm⟩, fun k => by simp only [runP, e, forceP_eq]⟩
end

section
variable {a b x K Z : ℝ}

private theorem beR_eq (ha : 0 < a) (hK : 0 < K) (f g : ℤ) (n : ℕ) : beR (a * K) (b * K) K (x * Z) Z f g n =
    K ^ 3 * Z * ((a + (2 * n + 1)) * (a + (2 * n + 3))) * ((n + 1) + f * ((n + 1) * (b - (n + 1)) * x / (a + 2 * (n + 1) - 1)) +
      (a + (n + 1)) / (a + 2 * (n + 1) + 1) * (g * (a - (a + b) * x) + 1 + (n + 1) * (2 - x))) := by
  have p1 : 0 < a + (2 * (n : ℝ) + 1) := by positivity
  have p2 : 0 < a + (2 * (n : ℝ) + 3) := by positivity
  rw [show a + 2 * ((n : ℝ) + 1) - 1 = a + (2 * n + 1) by ring, show a + 2 * ((n : ℝ) + 1) + 1 = a + (2 * n + 3) by ring]
  unfold beR; field_simp; ring

private theorem os_pos (ha : 0 < a) (hK : 0 < K) (hZ : 0 < Z) : ∀ n, 0 < os a K Z n
  | 0 => one_pos
  | n + 1 => by
    have := os_pos ha hK hZ n
    have p1 : 0 < a + (2 * (n : ℝ) + 1) := by positivity
    have p2 : 0 < (if n = 0 then 1 else (a + (2 * (n : ℝ) - 1)) * K) := by
      split
      · exact one_pos
      · rename_i h
        have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
        exact mul_pos (by linarith only [this, ha]) hK
    rw [os]; positivity

private theorem rR_ok (σ : ℤ) (ha : 0 < a) (hK : 0 < K) (hZ : 0 < Z) {y0 y1 r1 : ℝ} (h1 : y1 = r1 * (K * Z * ((a + 1) * K))) : ∀ n : ℕ,
    rR σ (a * K) (b * K) K (x * Z) Z y0 y1 n = os a K Z n * rg σ a b x y0 r1 n
  | 0 => by rw [rR_zero, os, rg, one_mul]
  | 1 => by rw [rR_one, os, os, rg, h1, ite_eq_left rfl]; push_cast; ring
  | n + 2 => by
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have p1 : 0 < a + (2 * (n : ℝ) + 1) := by positivity
    have p2 : 0 < a + (2 * (n : ℝ) + 3) := by positivity
    have hs : (if n = 0 then 1 else a * K + (2 * n - 1) * K) = if n = 0 then 1 else (a + (2 * n - 1)) * K := by split <;> ring
    have i1 := rR_ok (y0 := y0) σ ha hK hZ h1 n
    have i2 := rR_ok (y0 := y0) σ ha hK hZ h1 (n + 1)
    have o2 : os a K Z (n + 2) = os a K Z (n + 1) * (K * Z * ((a + (2 * ((n + 1 : ℕ) : ℝ) - 1)) * K) * ((a + (2 * ((n + 1 : ℕ) : ℝ) + 1)) * K)) := by
      rw [os, ite_eq_right (Nat.succ_ne_zero n)]
    rw [rR_succ, rg, i1, i2, beR_eq ha hK, alR, hs, o2, os]
    have e1 : a + 2 * ((n : ℝ) + 1) - 1 = a + (2 * n + 1) := by ring
    have e2 : a + 2 * ((n : ℝ) + 1) + 1 = a + (2 * n + 3) := by ring
    unfold bt ag
    push_cast
    rw [e1, e2, show a + (2 * ((n : ℝ) + 1) - 1) = a + (2 * n + 1) by ring, show a + (2 * ((n : ℝ) + 1) + 1) = a + (2 * n + 3) by ring]
    generalize (if n = 0 then (1 : ℝ) else (a + (2 * n - 1)) * K) = s0
    generalize rg σ a b x y0 r1 (n + 1) = Y1
    generalize rg σ a b x y0 r1 n = Y0
    generalize os a K Z n = o
    field_simp
    ring

/-- **A box.** -/
theorem grow_box {q : BE} {B' D E B2 D2 E2 : ℕ} (hg : q.grow B' D E = true) (hb : q.beta B2 D2 E2 = true) (hB : 0 < B') (hB2 : 0 < B2)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hK : 0 < q.K.r u v) (hZ : 0 < q.Z.r u v) (eA : q.A.r u v = a * q.K.r u v)
    (eB : q.B.r u v = b * q.K.r u v) {x0 : ℝ} (e0 : x0 = q.X.r u v / q.Z.r u v) (h0 : 0 < x) (hx : x ≤ x0) :
    rg 1 a b x 1 (a / (a + 1) * (|a - (a + b) * x| + 1)) 14 ≤ 2048 * qn a b x 14 ∧ rg 1 a b x 0 1 14 ≤ 2048 * pn a b x 14 ∧
      ∀ n : ℕ, n < 13 → bta a b x (n + 1) ≤ 2 * bt a b x (n + 1) := by
  obtain ⟨s, hs, ex⟩ : ∃ s, 0 ≤ s ∧ q.X.r u v = x * (q.Z.r u v * (1 + s)) := by
    refine ⟨x0 / x - 1, by rw [sub_nonneg, le_div_iff₀ h0]; linarith only [hx], ?_⟩
    rw [e0]; field_simp; ring
  have ok : ∀ B' D E, BoxOK B' D E (fun u v _ => q.A.r u v) (fun u v _ => q.B.r u v) (fun u v _ => q.K.r u v) (fun u v _ => q.X.r u v)
      (fun u v s => q.Z.r u v * (1 + s)) (q.bos B' D E) := fun B' D E =>
    ⟨q.A.ok B' D E, q.B.ok B' D E, q.K.ok B' D E, q.X.ok B' D E, mulP_ok (q.Z.ok B' D E) ((addP_ok (cP_ok 1) sP_ok).congr fun u v s => by push_cast; rfl)⟩
  have hZ' : 0 < q.Z.r u v * (1 + s) := by positivity
  have eA1 : 0 < a + 1 := by positivity
  have hq : a * q.K.r u v * (a * q.K.r u v * (q.Z.r u v * (1 + s)) - (a * q.K.r u v + b * q.K.r u v) * (x * (q.Z.r u v * (1 + s))) +
      q.K.r u v * (q.Z.r u v * (1 + s))) = bt a b x 0 * (q.K.r u v * (q.Z.r u v * (1 + s)) * ((a + 1) * q.K.r u v)) := by
    unfold bt; field_simp; ring
  have hq' : a * q.K.r u v * (-(a * q.K.r u v * (q.Z.r u v * (1 + s)) - (a * q.K.r u v + b * q.K.r u v) * (x * (q.Z.r u v * (1 + s)))) +
      q.K.r u v * (q.Z.r u v * (1 + s))) =
        a / (a + 1) * (-(a - (a + b) * x) + 1) * (q.K.r u v * (q.Z.r u v * (1 + s)) * ((a + 1) * q.K.r u v)) := by
    field_simp
  have hp : q.K.r u v * (q.Z.r u v * (1 + s)) * (a * q.K.r u v + q.K.r u v) = 1 * (q.K.r u v * (q.Z.r u v * (1 + s)) * ((a + 1) * q.K.r u v)) := by
    ring
  have o := os_pos ha hK hZ' 14
  obtain ⟨S, S', e⟩ := runP_ok (ok B' D E) 13
  rw [BE.grow, forceB_eq, e, Bool.and_eq_true, Bool.and_eq_true] at hg
  refine ⟨?_, ?_, ?_⟩
  · rcases abs_cases (a - (a + b) * x) with ⟨l, -⟩ | ⟨l, -⟩ <;> rw [l]
    · have k := nnP_spec (addP_ok (smulP_ok 2048 S'.a1) (smulP_ok (-1) S'.b1)) (nnH_nnP hB hg.1.1) hB hu hv hs
      simp only [sR, q0, eA, eB, ex] at k
      rw [rR_ok (-1) ha hK hZ' hq, rR_ok 1 ha hK hZ' hq, rg_neg] at k
      push_cast at k
      refine le_of_mul_le_mul_left ?_ o
      rw [show a / (a + 1) * (a - (a + b) * x + 1) = bt a b x 0 by unfold bt; simp]
      change _ ≤ _ * (2048 * rc a b x 1 (bt a b x 0) 14)
      linarith only [k]
    · have k := nnP_spec (addP_ok (smulP_ok 2048 S'.a1) (smulP_ok (-1) S'.e1)) (nnH_nnP hB hg.2) hB hu hv hs
      simp only [sR, q0, q0', eA, eB, ex] at k
      rw [rR_ok (-1) ha hK hZ' hq, rR_ok 1 ha hK hZ' hq', rg_neg] at k
      push_cast at k
      refine le_of_mul_le_mul_left ?_ o
      change _ ≤ _ * (2048 * rc a b x 1 (bt a b x 0) 14)
      linarith only [k]
  · have k := nnP_spec (addP_ok (smulP_ok 2048 S'.c1) (smulP_ok (-1) S'.d1)) (nnH_nnP hB hg.1.2) hB hu hv hs
    simp only [sR, p0, eA, ex] at k
    simp only [eB] at k
    rw [rR_ok (-1) ha hK hZ' hp, rR_ok 1 ha hK hZ' hp, rg_neg] at k
    push_cast at k
    refine le_of_mul_le_mul_left ?_ o
    change _ ≤ _ * (2048 * rc a b x 0 1 14)
    linarith only [k]
  · intro n hn
    rw [BE.beta, forceB_eq, List.all_eq_true] at hb
    have h := hb n (List.mem_range.2 hn)
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨k11, k13⟩, k31⟩, k33⟩ := h
    have w : ∀ {f g : ℤ}, nnP B2 D2 E2 (D2 * E2 * E2) (beP (q.bos B2 D2 E2) f g n) = true →
        0 ≤ (n + 1 : ℝ) + f * ((n + 1) * (b - (n + 1)) * x / (a + 2 * (n + 1) - 1)) +
          (a + (n + 1)) / (a + 2 * (n + 1) + 1) * (g * (a - (a + b) * x) + 1 + (n + 1) * (2 - x)) := fun {f g} h => by
      have k := nnP_spec (beP_ok (ok B2 D2 E2) f g n) h hB2 hu hv hs
      simp only [eA, eB, ex] at k
      rw [beR_eq ha hK] at k
      exact nonneg_of_mul_nonneg_right k (by positivity)
    have w11 := w k11
    have w13 := w k13
    have w31 := w k31
    have w33 := w k33
    unfold bta bt
    push_cast at w11 w13 w31 w33
    generalize (n + 1 : ℝ) * (b - (n + 1)) * x / (a + 2 * (n + 1) - 1) = T at *
    generalize (a + ((n : ℝ) + 1)) / (a + 2 * (n + 1) + 1) = F at *
    generalize a - (a + b) * x = L at *
    rcases abs_cases T with ⟨t, -⟩ | ⟨t, -⟩ <;> rcases abs_cases L with ⟨l, -⟩ | ⟨l, -⟩ <;> rw [t, l]
    · linarith only [w11]
    · linarith only [w13]
    · linarith only [w31]
    · linarith only [w33]
end

end Mathri.Special.BetaincReg
