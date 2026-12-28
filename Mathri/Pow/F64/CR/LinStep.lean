/-
One step of Horner's scheme in the accurate logarithm and exponential of the correctly rounded
binary64 `pow`, as the C functions `pow_log_step` and `pow_exp_step`: the accurate paths of `pow`
and of the functions built on it (`compoundn`, `rootn`, `lgamma`, `tgamma`) run about fifty of
them, and inlined they were most of their C.
-/
module

public import Mathri.IR.LinLong

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The body of `pow_exp_step`, on the words of `v`, `h` and `k`. -/
def gEStepB : Gen (List ℕ) := do
  let c ⇐ Gen.noted "k + v*h/2^256, a step of Horner's scheme for 2^v" gCst
  let m ⇐ mulLimbs c.1 (List.range' 0 8) (List.range' 8 8)
  let s ⇐ gAdd c (List.range' 16 8) (m.drop 8)
  return s.take 8

/-- `k + ⌊v·h/2^256⌋` in 8 limbs, as the C function `pow_exp_step`. -/
def gEStepC (v h k : List ℕ) : Gen (List ℕ) :=
  Gen.call "pow_exp_step" .cold 24 gEStepB (v ++ h ++ k)
    (params := ["v", "h", "k"].flatMap limbNames)

theorem gEStepC_spec (ρ₀ : Env Γ₀) {v h k : List ℕ} {V H K : ℕ}
    (hb : K + V * H / 2 ^ 256 < 2 ^ 256) :
    Spec ρ₀ (gEStepC v h k) (fun vs => LV vs v 8 V ∧ LV vs h 8 H ∧ LV vs k 8 K)
      (fun o vs => LV vs o 8 (K + V * H / 2 ^ 256)) := by
  have hbody : Spec (Γ₀ := []) .nil gEStepB
      (fun vs => LV vs (List.range' 0 8) 8 V ∧ LV vs (List.range' 8 8) 8 H ∧
        LV vs (List.range' 16 8) 8 K)
      (fun o vs => LV vs o 8 (K + V * H / 2 ^ 256)) := by
    unfold gEStepB
    refine Spec.start fun vs0 ⟨h1, h2, h3⟩ => ?_
    refine Spec.gen_step (gCst_spec (Γ₀ := []) .nil) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gMulLV_spec (Γ₀ := []) .nil (c := c) (va := V) (vb := H) (by norm_num))
      (fun vs hx => ⟨hc.mono hx, h1.mono (by ext_tac), h2.mono (by ext_tac)⟩) fun m vs2 e2 hm => ?_
    refine Spec.gen_step (gAdd_spec (Γ₀ := []) .nil (c := c) (n := 8) (vx := K)
        (vy := V * H / 2 ^ (32 * 8)))
      (fun vs hx => ⟨hc.mono (by ext_tac), h3.mono (by ext_tac), (LV.dropDiv hm 8).mono hx⟩)
      fun s vs3 e3 hs => ?_
    exact Spec.ret fun vs hx => ((LV.takeMod hs 8 (by norm_num)).mono hx).eq (Nat.mod_eq_of_lt hb)
  unfold gEStepC
  refine Spec.intro fun vs0 ⟨h1, h2, h3⟩ => ?_
  have l1 := h1.2.1
  have l2 := h2.2.1
  have l3 := h3.2.1
  have hl : (v ++ h ++ k).length = 24 := by simp [l1, l2, l3]
  have t1 : ((v ++ h ++ k).drop 0).take 8 = v := by
    rw [List.drop_zero, List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have t2 : ((v ++ h ++ k).drop 8).take 8 = h := by
    rw [List.append_assoc, show 8 = v.length by omega, List.drop_left, l1,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have t3 : ((v ++ h ++ k).drop 16).take 8 = k := by
    rw [show 16 = (v ++ h).length by simp [l1, l2], List.drop_left, List.take_of_length_le (by omega)]
  refine (callLV_spec ρ₀ (name := "pow_exp_step") (hint := .cold) hbody hl).conseq
    (fun vs e => ?_) (fun _ _ h => h)
  subst e
  exact ⟨LV.mem3 h1 h2 h3, LV.args h1 (by omega) t1, LV.args h2 (by omega) t2, LV.args h3 (by omega) t3⟩

/-- The body of `pow_log_step`, on the words of `a`, `h`, `k` and `neg`. -/
def gLStepB : Gen (List ℕ) := do
  let c ⇐ Gen.noted "k + a*h/2^128 if neg = 1, else k - a*h/2^128: a step for the logarithm" gCst
  let m ⇐ mulLimbs c.1 (List.range' 0 4) (List.range' 4 10)
  let s ⇐ gAdd c (List.range' 14 10) (m.drop 4)
  let t ⇐ subLimbs c.1 c.2.1 (List.range' 14 10) (m.drop 4)
  selLimbs 24 (s.take 10) (t.take 10)

/-- `k ± ⌊a·h/2^128⌋` in 10 limbs (`+` for the word `neg = 1`), as the C function `pow_log_step`. -/
def gLStepC (neg : ℕ) (a h k : List ℕ) : Gen (List ℕ) :=
  Gen.call "pow_log_step" .cold 25 gLStepB (a ++ h ++ k ++ [neg])
    (params := limbNames "a" 4 ++ limbNames "h" 10 ++ limbNames "k" 10 ++ ["neg"])

theorem gLStepC_spec (ρ₀ : Env Γ₀) {neg : ℕ} {nb : Bool} {a h k : List ℕ} {A H K : ℕ}
    (hc : K + A * H / 2 ^ 128 < 2 ^ (32 * 10)) (hp : nb = false → A * H / 2 ^ 128 ≤ K) :
    Spec ρ₀ (gLStepC neg a h k)
      (fun vs => LV vs a 4 A ∧ LV vs h 10 H ∧ LV vs k 10 K ∧ Has vs neg (ow (if nb then 1 else 0)))
      (fun o vs => LV vs o 10 (if nb then K + A * H / 2 ^ 128 else K - A * H / 2 ^ 128)) := by
  have hbody : Spec (Γ₀ := []) .nil gLStepB
      (fun vs => LV vs (List.range' 0 4) 4 A ∧ LV vs (List.range' 4 10) 10 H ∧
        LV vs (List.range' 14 10) 10 K ∧ Has vs 24 (ow (if nb then 1 else 0)))
      (fun o vs => LV vs o 10 (if nb then K + A * H / 2 ^ 128 else K - A * H / 2 ^ 128)) := by
    unfold gLStepB
    refine Spec.start fun vs0 ⟨h1, h2, h3, h4⟩ => ?_
    refine Spec.gen_step (gCst_spec (Γ₀ := []) .nil) (fun _ _ => trivial) fun c vs1 e1 hc' => ?_
    refine Spec.gen_step (gMulLV_spec (Γ₀ := []) .nil (c := c) (va := A) (vb := H) (by norm_num))
      (fun vs hx => ⟨hc'.mono hx, h1.mono (by ext_tac), h2.mono (by ext_tac)⟩) fun m vs2 e2 hm => ?_
    have hm4 := LV.dropDiv hm 4
    refine Spec.gen_step (gAdd_spec (Γ₀ := []) .nil (c := c) (n := 10) (vx := K)
        (vy := A * H / 2 ^ (32 * 4)))
      (fun vs hx => ⟨hc'.mono (by ext_tac), h3.mono (by ext_tac), hm4.mono hx⟩)
      fun s vs3 e3 hs => ?_
    refine Spec.gen_step (gSubL_spec (Γ₀ := []) .nil (c := c) (n := 10) (vx := K)
        (vy := A * H / 2 ^ (32 * 4)))
      (fun vs hx => ⟨hc'.mono (by ext_tac), h3.mono (by ext_tac), hm4.mono (by ext_tac)⟩)
      fun t vs4 e4 ht => ?_
    refine Spec.last (gSel_spec (Γ₀ := []) .nil (s := 24) (w := ow (if nb then 1 else 0)) (n := 10))
      (fun vs hx => ⟨h4.mono (by ext_tac), (LV.takeMod hs 10 (by norm_num)).mono (by ext_tac),
        (LV.takeMod ht 10 (by norm_num)).mono hx⟩) fun o vs _ ho => ho.eq ?_
    rw [sel01, show 32 * 4 = 128 by norm_num]
    cases nb
    · have := hp rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte]
      exact Nat.mod_eq_of_lt hc
  unfold gLStepC
  refine Spec.intro fun vs0 ⟨h1, h2, h3, h4⟩ => ?_
  have l1 := h1.2.1
  have l2 := h2.2.1
  have l3 := h3.2.1
  have hl : (a ++ h ++ k ++ [neg]).length = 25 := by simp [l1, l2, l3]
  have t1 : ((a ++ h ++ k ++ [neg]).drop 0).take 4 = a := by
    rw [List.drop_zero, List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have t2 : ((a ++ h ++ k ++ [neg]).drop 4).take 10 = h := by
    rw [List.append_assoc, List.append_assoc, show 4 = a.length by omega, List.drop_left,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have t3 : ((a ++ h ++ k ++ [neg]).drop 14).take 10 = k := by
    rw [List.append_assoc, show 14 = (a ++ h).length by simp [l1, l2], List.drop_left,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  refine (callLV_spec ρ₀ (name := "pow_log_step") (hint := .cold) hbody hl).conseq
    (fun vs e => ?_) (fun _ _ h => h)
  subst e
  refine ⟨fun i hi => ?_, LV.args h1 (by omega) t1, LV.args h2 (by omega) t2, LV.args h3 (by omega) t3,
    ⟨by simp [l1, l2, l3], ?_⟩⟩
  · rcases List.mem_append.1 hi with h | h
    · exact LV.mem3 h1 h2 h3 i h
    · rw [List.mem_singleton.1 h]; exact h4.1
  · rw [List.map_append, List.getD_append_right _ _ _ _ (by simp [l1, l2, l3])]
    simpa [l1, l2, l3] using h4.2

end Mathri.Pow
