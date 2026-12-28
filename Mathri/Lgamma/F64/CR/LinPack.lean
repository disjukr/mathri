/-
Packed tables of signed coefficients for the accurate path of `lgamma` and `tgamma`. The coefficients
of a cell get smaller with the degree, so the high limbs of most are only a sign: the `k`-th
coefficient of every cell is stored in `W k` limbs of 32 bits (`packRow`, `packTab`), and `gSx` puts
back the others. `gPhor` is Horner's scheme `Mathri.Lgamma.fhor` on such a table.
-/
module

public import Mathri.Lgamma.F64.CR.LinArith

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The table -/

/-- The words of the coefficients `A`, the `k`-th in `W k` limbs of its two's complement. -/
def packRow : List ℕ → List ℤ → List (BitVec 64)
  | w :: W, a :: A => ((List.range w).map fun l => ow (w256 a / 2 ^ (32 * l) % 2 ^ 32)) ++ packRow W A
  | _, _ => []

/-- The rows, `S` words each, and zeros up to `N` words. -/
def packTab (rows : List (List ℤ)) (W : List ℕ) (S N : ℕ) : List (BitVec 64) :=
  let R := rows.map (packRow W)
  (List.range N).map fun n => (R.getD (n / S) []).getD (n % S) 0

/-- Every coefficient is in its limbs with its sign. -/
def packOK : List ℕ → List ℤ → Bool
  | w :: W, a :: A => decide (1 ≤ w ∧ w ≤ 8 ∧ a.natAbs < 2 ^ (32 * w - 1)) && packOK W A
  | [], [] => true
  | _, _ => false

theorem packRow_length : ∀ {W : List ℕ} {A : List ℤ}, packOK W A = true → (packRow W A).length = W.sum
  | [], [], _ => rfl
  | w :: W, a :: A, h => by
      simp only [packOK, Bool.and_eq_true] at h
      simp [packRow, packRow_length h.2]
  | [], _ :: _, h => by simp [packOK] at h
  | _ :: _, [], h => by simp [packOK] at h

private theorem packRow_lt : ∀ (W : List ℕ) (A : List ℤ), ∀ w ∈ packRow W A, w.toNat < 2 ^ 32
  | [], _, w, h => by simp [packRow] at h
  | _ :: _, [], w, h => by simp [packRow] at h
  | v :: W, a :: A, w, h => by
      rw [packRow, List.mem_append] at h
      rcases h with h | h
      · simp only [List.mem_map, List.mem_range] at h
        obtain ⟨l, -, rfl⟩ := h
        rw [BitVec.toNat_ofNat]; omega
      · exact packRow_lt W A w h

theorem packTab_length (rows : List (List ℤ)) (W : List ℕ) (S N : ℕ) :
    (packTab rows W S N).length = N := by simp [packTab]

theorem packTab_lt (rows : List (List ℤ)) (W : List ℕ) (S N : ℕ) :
    ∀ w ∈ packTab rows W S N, w.toNat < 2 ^ 32 := by
  intro w hw
  simp only [packTab, List.mem_map, List.mem_range] at hw
  obtain ⟨n, -, rfl⟩ := hw
  generalize n / S = i
  generalize n % S = l
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases rows[i]? with
  | none => simp
  | some r =>
      simp only [Option.map_some, Option.getD_some]
      rcases h : (packRow W r)[l]? with _ | v
      · simp
      · exact packRow_lt W r v (List.mem_of_getElem? h)

/-- The words of the row `i`. -/
theorem packTab_getD {rows : List (List ℤ)} {W : List ℕ} {S N i l : ℕ} (hi : i < rows.length)
    (hl : l < S) (hN : rows.length * S ≤ N) :
    (packTab rows W S N).getD (i * S + l) 0 = (packRow W (rows.getD i [])).getD l 0 := by
  have hn : i * S + l < N := by
    have h1 : (i + 1) * S ≤ rows.length * S := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at h1; omega
  rw [packTab, List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map, List.getElem_range,
    show (i * S + l) / S = i by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, Nat.add_zero],
    show (i * S + l) % S = l by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]]
  rw [List.getD_eq_getElem (rows.map _) _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem rows _ hi]

/-! ## Reading a coefficient -/

/-- The coefficient in the `w` words of `ws` from `base + o`, sign-extended to 8 limbs. -/
def gSx (c : ℕ × ℕ × ℕ) (ws : List (BitVec 64)) (base o w : ℕ) : Gen (List ℕ) := do
  let t ⇐ tabLimbs "" ws base o w
  let b ⇐ Gen.emit (.shr (t.getD (w - 1) 0) 31)
  let m ⇐ Gen.emit (.mul b c.1)
  return t ++ List.replicate (8 - w) m

private theorem w256_split {a : ℤ} {w : ℕ} (h1 : 1 ≤ w) (h8 : w ≤ 8) (ha : a.natAbs < 2 ^ (32 * w - 1)) :
    w256 a = w256 a % 2 ^ (32 * w) +
      2 ^ (32 * w) * ((if a < 0 then 1 else 0) * (2 ^ (32 * (8 - w)) - 1)) ∧
    w256 a % 2 ^ (32 * w) / 2 ^ (32 * (w - 1)) % 2 ^ 32 / 2 ^ 31 = if a < 0 then 1 else 0 := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (32 * (w - 1)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ (32 * (8 - w)) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  have hK0 : 0 < K := by rw [hK]; positivity
  have e1 : 2 ^ (32 * w) = 2 ^ 32 * P := by rw [hP, ← Nat.pow_add]; congr 1; omega
  have e2 : 2 ^ (32 * w - 1) = 2 ^ 31 * P := by rw [hP, ← Nat.pow_add]; congr 1; omega
  have e3 : 2 ^ 256 = 2 ^ 32 * P * K := by
    rw [hP, hK, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [e2] at ha
  rw [← hP, ← hK, e1]
  obtain ⟨n, hn⟩ : ∃ n, n = a.natAbs := ⟨_, rfl⟩
  rw [← hn] at ha
  have hQ : 2 ^ 32 * P ≤ 2 ^ 32 * P * K := Nat.le_mul_of_pos_right _ hK0
  by_cases h0 : a < 0
  · have hw : w256 a = 2 ^ 256 - n := by unfold w256; clear * - h0 hn ha hQ e3; omega
    have hs : w256 a = 2 ^ 32 * P * (K - 1) + (2 ^ 32 * P - n) := by
      rw [hw, e3, Nat.mul_sub, Nat.mul_one]
      clear * - hQ ha h0 hn
      omega
    have hr : 2 ^ 32 * P - n < 2 ^ 32 * P := by clear * - h0 hn hP0; omega
    have hm : w256 a % (2 ^ 32 * P) = 2 ^ 32 * P - n := by
      rw [hs, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hd1 : (2 ^ 32 * P - n) / P < 2 ^ 32 := (Nat.div_lt_iff_lt_mul hP0).2 hr
    have hd2 : 2 ^ 31 ≤ (2 ^ 32 * P - n) / P :=
      (Nat.le_div_iff_mul_le hP0).2 (by clear * - ha; omega)
    rw [hm, ite_eq_left h0]
    exact ⟨by rw [hs, Nat.one_mul, Nat.add_comm], by clear * - hd1 hd2; omega⟩
  · have hw : w256 a = n := by unfold w256; clear * - h0 hn ha hQ e3; omega
    have hr : n < 2 ^ 32 * P := by clear * - ha; omega
    have hd : n / P < 2 ^ 31 := (Nat.div_lt_iff_lt_mul hP0).2 ha
    rw [hw, Nat.mod_eq_of_lt hr, ite_eq_right h0]
    exact ⟨by simp, by rw [Nat.mod_eq_of_lt (lt_trans hd (by norm_num)), Nat.div_eq_of_lt hd]⟩

/-- `n` limbs of ones, or of zeros. -/
private theorem LV.ones {vs : List (BitVec 64)} {m b : ℕ} (h : Has vs m (ow (b * (2 ^ 32 - 1))))
    (hb : b ≤ 1) : ∀ n, LV vs (List.replicate n m) n (b * (2 ^ (32 * n) - 1))
  | 0 => ⟨by simp [Limbs], rfl, by simp [lval]⟩
  | n + 1 => by
      have h1 := (LV.single h (by omega)).append (LV.ones h hb n)
      refine (show List.replicate (n + 1) m = [m] ++ List.replicate n m from rfl) ▸ ⟨h1.1, ?_, ?_⟩
      · rw [h1.2.1]; omega
      · rw [h1.2.2]
        have e : 2 ^ (32 * (n + 1)) = 2 ^ 32 * 2 ^ (32 * n) := by rw [← Nat.pow_add]; congr 1; ring
        have p : 0 < 2 ^ (32 * n) := by positivity
        rw [e]
        interval_cases b <;> omega

private theorem gSx_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {ws : List (BitVec 64)}
    (hws : ∀ w ∈ ws, w.toNat < 2 ^ 32) (hlen : ws.length ≤ 2 ^ 32) {base o w : ℕ} {B : BitVec 64}
    {a : ℤ} (h1 : 1 ≤ w) (h8 : w ≤ 8) (ha : a.natAbs < 2 ^ (32 * w - 1)) (hb : B.toNat + o + w ≤ ws.length)
    (hv : ∀ l < w, ws.getD (B.toNat + o + l) 0 = ow (w256 a / 2 ^ (32 * l) % 2 ^ 32)) :
    Spec ρ₀ (gSx c ws base o w) (fun vs => Cst vs c ∧ Has vs base B) (fun r vs => SV vs r a) := by
  obtain ⟨s1, s2⟩ := w256_split h1 h8 ha
  have hT := wsVal_digits (ws := ws) (s := B.toNat + o) (k := w) (N := w256 a) hv
  have hab : |a| < 2 ^ 255 := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold gSx
  refine Spec.start fun vs0 ⟨hc, hB⟩ => ?_
  refine Spec.gen_step (tabLimbs_spec ρ₀ hws o w hb hlen) (fun vs hx => hB.mono hx)
    fun t vs1 e1 ht => ?_
  have ht' : LV vs1 t w (w256 a % 2 ^ (32 * w)) := ⟨ht.1, ht.2.1, by rw [ht.2.2, hT]⟩
  have hl := ht'.limb (k := w - 1) (by omega)
  refine Spec.emit_step (w := ow (if a < 0 then 1 else 0))
    (fun vs hx => by rw [sem_shr (hl.mono hx), ow_shr (by omega), s2]) fun b vs2 e2 hbw => ?_
  refine Spec.emit_step (w := ow ((if a < 0 then 1 else 0) * (2 ^ 32 - 1)))
    (fun vs hx => by rw [sem_mul (hbw.mono hx) (hc.1.mono (by ext_tac)), ← ow_mul]; rfl)
    fun m vs3 e3 hm => ?_
  refine Spec.ret fun vs hx => ⟨?_, hab⟩
  have h := (ht'.mono (show Ext vs1 vs by ext_tac)).append
    (LV.ones (hm.mono hx) (by split_ifs <;> omega) (8 - w))
  exact ⟨h.1, by rw [h.2.1]; omega, by rw [h.2.2]; exact s1.symm⟩

/-! ## Horner's scheme -/

/-- `fhor` on the coefficients from `base + o`, of `W` limbs each, at `±az` (`sz` the sign). -/
def gPhor (c : ℕ × ℕ × ℕ) (ws : List (BitVec 64)) (base sz : ℕ) (az : List ℕ) :
    List ℕ → ℕ → Gen (List ℕ)
  | [], _ => return List.replicate 8 c.2.2
  | [w], o => gSx c ws base o w
  | w :: w' :: W, o => do
      let H ⇐ gPhor c ws base sz az (w' :: W) (o + w)
      let a ⇐ gSx c ws base o w
      gHStepC sz az H a

theorem gPhor_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {ws : List (BitVec 64)}
    (hws : ∀ w ∈ ws, w.toNat < 2 ^ 32) (hlen : ws.length ≤ 2 ^ 32) {base sz : ℕ} {B : BitVec 64}
    {az : List ℕ} {z : ℤ} (hz : z.natAbs ≤ 2 ^ 192) :
    ∀ (W : List ℕ) (A : List ℤ) (o : ℕ), packOK W A = true → B.toNat + o + W.sum ≤ ws.length →
      (∀ l < W.sum, ws.getD (B.toNat + o + l) 0 = (packRow W A).getD l 0) → mbnd A < 2 ^ 254 →
      Spec ρ₀ (gPhor c ws base sz az W o)
        (fun vs => Cst vs c ∧ Has vs base B ∧ Has vs sz (ow (if decide (z < 0) then 1 else 0)) ∧
          LV vs az 8 z.natAbs)
        (fun H vs => SV vs H (fhor z A))
  | [], [], o, _, _, _, _ => by
      unfold gPhor
      exact Spec.start fun vs0 ⟨hc, _⟩ => Spec.ret fun vs hx => SV.zero (hc.2.2.mono hx)
  | [], _ :: _, _, h, _, _, _ => by simp [packOK] at h
  | _ :: _, [], _, h, _, _, _ => by simp [packOK] at h
  | w :: W, a :: A, o, h, hb, hv, hm => by
      simp only [packOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h8, ha⟩, hW⟩ := h
      rw [List.sum_cons] at hb hv
      have hva : ∀ l < w, ws.getD (B.toNat + o + l) 0 = ow (w256 a / 2 ^ (32 * l) % 2 ^ 32) := by
        intro l hl
        rw [hv l (by omega), packRow, List.getD_append _ _ _ _ (by simpa using hl),
          List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_range]
      have hvA : ∀ l < W.sum, ws.getD (B.toNat + (o + w) + l) 0 = (packRow W A).getD l 0 := by
        intro l hl
        have := hv (w + l) (by omega)
        rw [packRow, List.getD_append_right _ _ _ _ (by simp)] at this
        simpa [Nat.add_assoc] using this
      have hSx := gSx_spec ρ₀ (c := c) hws hlen (base := base) (o := o) (B := B) h1 h8 ha (by omega) hva
      match W, A, hW, hvA, hm with
      | [], [], _, _, _ =>
          unfold gPhor
          exact hSx.conseq (fun _ h => ⟨h.1, h.2.1⟩) fun _ _ h => h
      | [], _ :: _, hW, _, _ => simp [packOK] at hW
      | _ :: _, [], hW, _, _ => simp [packOK] at hW
      | w' :: W', a' :: A', hW, hvA, hm =>
          have hm' : mbnd (a' :: A') < 2 ^ 254 := by rw [mbnd] at hm; omega
          have hH := fhor_abs_le hz (a' :: A')
          have hP := fmul_abs_le (h := fhor z (a' :: A')) hz
          have hsum : |a + fmul z (fhor z (a' :: A'))| < 2 ^ 255 := by
            have := Int.natAbs_add_le a (fmul z (fhor z (a' :: A')))
            rw [mbnd] at hm; rw [Int.abs_eq_natAbs]; omega
          have hprod : z.natAbs * (fhor z (a' :: A')).natAbs < 2 ^ 447 :=
            lt_of_le_of_lt (Nat.mul_le_mul hz (show (fhor z (a' :: A')).natAbs ≤ 2 ^ 254 by omega))
              (by norm_num)
          unfold gPhor
          refine Spec.start fun vs0 ⟨hc, hB, hs, haz⟩ => ?_
          refine Spec.gen_step (gPhor_spec ρ₀ hws hlen hz (w' :: W') (a' :: A') (o + w) hW (by omega)
              hvA hm')
            (fun vs hx => ⟨hc.mono hx, hB.mono hx, hs.mono hx, haz.mono hx⟩) fun H vs1 e1 hH1 => ?_
          refine Spec.gen_step hSx (fun vs hx => ⟨hc.mono (by ext_tac), hB.mono (by ext_tac)⟩)
            fun t vs2 e2 ht => ?_
          exact Spec.last (gHStepC_spec ρ₀ (sz := sz) (az := az) (Hl := H) (z := z) hprod hsum)
            (fun vs hx => ⟨hs.mono (by ext_tac), haz.mono (by ext_tac), hH1.mono (by ext_tac),
              ht.mono hx⟩) fun S vs _ hS => hS

end Mathri.Lgamma
