/-
What the checks of `Mathri.Special.BetaincReg.F64.MidProg` prove of the program's polynomial `mdR`: `nBox_spec`, `lBox_spec`.
-/
module

public import Mathri.Special.BetaincReg.F64.MidProg
import Mathri.Special.BetaincReg.UniSpec
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Tab.Mid Tab.MidZ

section
variable {b : Bx} {β : Type} {x : ℝ → ℝ → ℝ → ℝ}

theorem tab_hp {X : HP} (hX : IsH b x X) {F : β → HP} {r : β → ℝ → ℝ → ℝ → ℝ} (h : ∀ a, IsH b (r a) (F a)) :
    ∀ l : List β, IsH b (fun u v s => tab Alg.re (x u v s) (fun a => r a u v s) l) (tab (Alg.hp b) X F l)
  | [] => hp_c 0
  | [a] => h a
  | a :: c :: l => by
    rw [tab, hp_fo]
    · exact hp_add (h a) (hp_mul hX (tab_hp hX h (c :: l)))
    · simp

theorem tabN_hp {N : ℕ} {X : HP} (hX : IsH b x X) {F : β → HP} {r : β → ℝ → ℝ → ℝ → ℝ} (h : ∀ a, IsH b (r a) (F a)) :
    ∀ (l : List β) (e : ℕ), IsH b (fun u v s => tabN Alg.re (x u v s) N (fun a => r a u v s) e l) (tabN (Alg.hp b) X N F e l)
  | [], _ => hp_c 0
  | [a], _ => hp_sm _ (h a)
  | a :: c :: l, e => by
    rw [tabN, hp_fo]
    · exact hp_add (hp_sm _ (h a)) (hp_mul hX (tabN_hp hX h (c :: l) (e - 1)))
    · simp

private theorem tabN_du {N : ℕ} {X : DH} (hX : IsD b x X) {F : β → DH} {r : β → ℝ → ℝ → ℝ → ℝ} (h : ∀ a, IsD b (r a) (F a)) :
    ∀ (l : List β) (e : ℕ), IsD b (fun u v s => tabN Alg.re (x u v s) N (fun a => r a u v s) e l) (tabN (Alg.du b) X N F e l)
  | [], _ => du_c 0
  | [a], _ => du_sm _ (h a)
  | a :: c :: l, e => by
    rw [tabN, du_fo]
    · exact du_add (du_sm _ (h a)) (du_mul hX (tabN_du hX h (c :: l) (e - 1)))
    · simp
end

section
variable {b : Bx} {f g h : ℝ → ℝ → ℝ → ℝ}

private theorem mdJG_hp {F G H : HP} (hf : IsH b f F) (hg : IsH b g G) (hh : IsH b h H) (l : List (List (List ℤ))) :
    IsH b (fun u v s => mdJG Alg.re (f u v s) (g u v s) (h u v s) l) (mdJG (Alg.hp b) F G H l) :=
  tabN_hp hh (r := fun c u v s => tab Alg.re (f u v s) (tabN Alg.re (g u v s) 64 Alg.re.c 3) c)
    (tab_hp hf (r := fun c u v s => tabN Alg.re (g u v s) 64 Alg.re.c 3 c) fun c => tabN_hp hg (r := fun a _ _ _ => Alg.re.c a) hp_c c 3) l 6

private theorem mdJG_du {F G H : DH} (hf : IsD b f F) (hg : IsD b g G) (hh : IsD b h H) (l : List (List (List ℤ))) :
    IsD b (fun u v s => mdJG Alg.re (f u v s) (g u v s) (h u v s) l) (mdJG (Alg.du b) F G H l) :=
  tabN_du hh (r := fun c u v s => tab Alg.re (f u v s) (tabN Alg.re (g u v s) 64 Alg.re.c 3) c)
    (tab_ok hf (r := fun c u v s => tabN Alg.re (g u v s) 64 Alg.re.c 3 c) fun c => tabN_du hg (r := fun a _ _ _ => Alg.re.c a) du_c c 3) l 6

private theorem mdG_hp : IsH b (fun t B n => mdG Alg.re t B n) (mdG (Alg.hp b) (hx b) (hy b) (hz b)) := by
  simp only [mdG, hp_fo, re_fo]
  have hu := hp_add (hp_sm 256 (hx_ok (b := b))) (hp_c (-101))
  have hu2 := hp_mul hu hu
  have hQ := hp_mul hu2 hu2
  have h0 := hp_add (hp_sm 2 (hy_ok (b := b))) (hp_c (-1))
  have h1 := hp_add (hp_sm 112 (hz_ok (b := b))) (hp_c (-1))
  exact hp_add (hp_add (hp_add (hp_c _) (hp_mul hu (tabN_hp hu (r := fun a _ _ _ => Alg.re.c a) hp_c midCZ 26))) (hp_mul h0 (mdJG_hp h0 hu hQ _)))
    (hp_mul h1 (tab_hp h1 (r := fun l u v s => mdJG Alg.re _ _ _ l) (mdJG_hp h0 hu hQ) _))

private theorem mdMG_du : IsD b (fun t B _ => mdMG Alg.re t B) (mdMG (Alg.du b) (dx b) (dy b)) := by
  simp only [mdMG, du_fo, re_fo]
  have hu := du_add (du_sm 256 (dx_ok (b := b))) (du_c (-101))
  have hu2 := du_mul hu hu
  have hQ := du_mul hu2 hu2
  have h0 := du_add (du_sm 2 (dy_ok (b := b))) (du_c (-1))
  exact du_add (du_add (du_c _) (du_mul hu (tabN_du hu (r := fun a _ _ _ => Alg.re.c a) du_c midCZ 26))) (du_mul h0 (mdJG_du h0 hu hQ _))
end

private theorem row_re {u : ℝ} {r : List (BitVec 64)} {e : ℕ} (hl : r.length ≤ e + 1) (hr : ∀ w ∈ r, ivOK w = true) :
    tabN Alg.re u 64 Alg.re.c e (r.map iv) = 64 ^ e * 2 ^ 130 * hR (u / 64) wR r := by
  rw [tabN_re u (by norm_num) _ _ e (by simpa using hl), hR_map, hR_smul (u / (64 : ℕ)) (2 ^ 130) (r' := wR) (r := fun a => Alg.re.c (iv a)) fun w hw =>
      ivOK_spec (hr w hw)]
  push_cast; ring

private theorem jg_re {s0 u : ℝ} {l : List (List (List (BitVec 64)))} (hl : l.length ≤ 7)
    (h : ∀ c ∈ l, ∀ r ∈ c, r.length ≤ 4 ∧ ∀ w ∈ r, ivOK w = true) :
    mdJG Alg.re s0 u (u * u * (u * u)) (l.map (List.map (List.map iv))) = 2 ^ 130 * 64 ^ 27 * mdJ s0 (u / 64) l := by
  rw [mdJG, tabN_re _ (by norm_num) _ _ 6 (by simpa using hl), hR_map,
    hR_smul _ (64 ^ 3 * 2 ^ 130) (r' := hR s0 (hR (u / 64) wR)) fun c hc => ?_]
  · rw [mdJ, show u * u * (u * u) / ((64 ^ 4 : ℕ) : ℝ) = (u / 64) ^ 4 by push_cast; ring]
    push_cast; ring
  · rw [hR_tab, hR_map]
    exact hR_smul _ _ fun r hr => row_re (h c hc r hr).1 (h c hc r hr).2

/-- `mdG` is `mdR`. -/
theorem mdG_re (ok : mdOK = true) (t B n : ℝ) :
    mdG Alg.re t B n = 2 ^ 130 * 64 ^ 27 * mdR (2 * B - 1) (112 * n - 1) (4 * t - 101 / 64) := by
  simp only [mdOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := ok
  have ea : ((midAZ : ℤ) : ℝ) = 2 ^ 130 * (wR (midA.getD 0 0) + wR (midA.getD 1 0)) := by
    rw [← e3, Int.cast_add, ivOK_spec h4, ivOK_spec h5, mul_add]; rfl
  have e : ((4 * t - 101 / 64 : ℝ)) = (256 * t + -101) / 64 := by ring
  simp only [mdG, re_fo, re_add, re_mul, re_sm, re_c, ← e1, ← e2]
  rw [row_re (e := 26) h3 h2, List.headD_eq_head?_getD, List.head?_map, ← List.map_tail, hR_tab, hR_map]
  have hd : ∀ l ∈ mdT, l.length ≤ 7 ∧ ∀ c ∈ l, ∀ r ∈ c, r.length ≤ 4 ∧ ∀ w ∈ r, ivOK w = true := h1
  have hh : (mdT.head?.map (List.map (List.map (List.map iv)))).getD [] = (mdT.headD []).map (List.map (List.map iv)) := by
    rw [List.headD_eq_head?_getD]; cases mdT.head? <;> rfl
  have hm : (mdT.headD []).length ≤ 7 ∧ ∀ c ∈ mdT.headD [], ∀ r ∈ c, r.length ≤ 4 ∧ ∀ w ∈ r, ivOK w = true := by
    cases hT : mdT with
    | nil => simp
    | cons a l => exact hd a (by rw [hT]; exact List.mem_cons_self)
  rw [hh]
  push_cast
  rw [jg_re hm.1 hm.2, hR_smul _ (2 ^ 130 * 64 ^ 27) (r' := mdJ (2 * B + -1) ((256 * t + -101) / 64)) fun l hl => ?_]
  · rw [ea, mdR, mdM, mdW, e]
    simp only [sub_eq_add_neg]
    ring
  · exact jg_re (hd l (List.mem_of_mem_tail hl)).1 (hd l (List.mem_of_mem_tail hl)).2

/-- `mdMG` is `mdM`. -/
theorem mdMG_re (ok : mdOK = true) (t B : ℝ) : mdMG Alg.re t B = 2 ^ 130 * 64 ^ 27 * mdM (2 * B - 1) (4 * t - 101 / 64) := by
  have h := mdG_re ok t B (1 / 112)
  rw [mdR, show (112 * (1 / 112) - 1 : ℝ) = 0 by norm_num, zero_mul, add_zero] at h
  rw [← h]
  simp only [mdG, mdMG, re_fo, re_add, re_mul, re_sm, re_c]
  push_cast
  ring

/-- The polynomial in `t`, `b` and `n`. -/
noncomputable def mdP (t B n : ℝ) : ℝ := mdR (2 * B - 1) (112 * n - 1) (4 * t - 101 / 64)

private theorem t3_hp {b : Bx} (P : List (List (List ℤ))) :
    IsH b (fun u v s => t3 Alg.re s v u P) (t3 (Alg.hp b) (hz b) (hy b) (hx b) P) :=
  tab_hp hz_ok (r := fun a u v _ => t2 Alg.re v u a)
    (tab_hp hy_ok (r := fun a u _ _ => t1 Alg.re u a) (tab_hp hx_ok (r := fun a _ _ _ => Alg.re.c a) hp_c)) P

theorem nBox_spec (ok : mdOK = true) {P : List (List (List ℤ))} {K T : ℕ} {b : Bx} (h : nBox P K T b = true) (hB : 0 < b.B) {t B n : ℝ}
    (ht : b.X.In t) (hy : b.Y.In B) (hn : b.Z.In n) : |mR P n B t - mdP t B n| * K ≤ mR P n B t := by
  have k1 := hp_sm (64 ^ 27 : ℕ) (t3_hp (b := b) P)
  have l1 := mdG_hp (b := b)
  have ok' : ∀ s : ℤ, IsH b (fun u v w => Alg.re.add (Alg.re.sm (64 ^ 27 : ℕ) (t3 Alg.re w v u P)) (Alg.re.sm s
      (Alg.re.sub (Alg.re.sm (64 ^ 27 : ℕ) (t3 Alg.re w v u P)) (mdG Alg.re u v w)))) _ := fun s => by
    simp only [Alg.sub]
    exact hp_add k1 (hp_sm s (hp_add k1 (hp_sm (-1) l1)))
  simp only [nBox, forceH_eq, Bool.and_eq_true] at h
  have b1 := hnS_spec (ok' _) h.1 hB ht hy hn
  have b2 := hnS_spec (ok' _) h.2 hB ht hy hn
  simp only [Alg.sub, re_add, re_sm, mdG_re ok] at b1 b2
  change 0 ≤ _ + _ * (_ + _ * (_ * mdP t B n)) at b1 b2
  push_cast at b1 b2
  unfold mR
  generalize t3 Alg.re n B t P = f at *
  generalize mdP t B n = g at *
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  rw [show |f / 2 ^ 130 - g| * (K : ℝ) = |(f / 2 ^ 130 - g) * K| by rw [abs_mul, abs_of_nonneg K0], abs_le]
  constructor
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ 130 * 64 ^ 27) ?_ (by norm_num); linarith only [b1]
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ 130 * 64 ^ 27) ?_ (by norm_num); linarith only [b2]

theorem lBox_spec (ok : mdOK = true) {L lo T : ℕ} {b : Bx} (h : lBox L lo T b = true) (hB : 0 < b.B) (hZ : b.Z.In 0) {t B : ℝ}
    (ht : b.X.In t) (hy : b.Y.In B) :
    (∃ f', HasDerivAt (fun t => mdM (2 * B - 1) (4 * t - 101 / 64)) f' t ∧ |f'| ≤ L / 100) ∧ (lo / 1000 : ℝ) ≤ mdM (2 * B - 1) (4 * t - 101 / 64) := by
  obtain ⟨f', k1, k2, k3⟩ := mdMG_du (b := b)
  simp only [lBox, forceD_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have b1 := hnS_spec (hp_add (hp_c _) (hp_sm 100 k2)) h1 hB ht hy hZ
  have b2 := hnS_spec (hp_add (hp_c _) (hp_sm (-100) k2)) h2 hB ht hy hZ
  have b3 := hnS_spec (hp_add (hp_c _) (hp_sm 1000 k1)) h3 hB ht hy hZ
  simp only [re_add, re_sm, re_c, mdMG_re ok] at b1 b2 b3
  change 0 ≤ _ + _ * (_ * mdM (2 * B - 1) (4 * t - 101 / 64)) at b3
  push_cast at b1 b2 b3
  have k := (k3 t B 0).div_const (2 ^ 130 * 64 ^ 27)
  refine ⟨⟨f' t B 0 / (2 ^ 130 * 64 ^ 27), ?_, ?_⟩, ?_⟩
  · have e : (fun t => mdM (2 * B - 1) (4 * t - 101 / 64)) = fun t => mdMG Alg.re t B / (2 ^ 130 * 64 ^ 27) := funext fun s => by
      rw [mdMG_re ok, mul_div_cancel_left₀ _ (by norm_num)]
    rw [e]; exact k
  · rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ 130 * 64 ^ 27) ?_ (by norm_num)
      rw [mul_div_cancel₀ _ (by norm_num)]; linarith only [b1]
    · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ 130 * 64 ^ 27) ?_ (by norm_num)
      rw [mul_div_cancel₀ _ (by norm_num)]; linarith only [b2]
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ 130 * 64 ^ 27) ?_ (by norm_num); linarith only [b3]

end Mathri.Special.BetaincReg.F64
