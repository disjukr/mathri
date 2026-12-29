/-
The rows of the binary64 `jincpi`, from below: a row that passes its check has no argument where `J_1(πa)` is below `2^-200`. The
pair product that follows needs it, as its errors are partly absolute.
-/
module

public import Mathri.Special.Jincpi.F64.Row

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open Mathri.F64 Mathri.IR Mathri.Poly Mathri.Special.Ball Mathri.Special.BesselK Mathri.Special.BesselJ Mathri.Special.BesselJ.F64
  FloatLib.Floats

/-- A row without a zero. -/
private theorem regX_low {F : ℝ → ℝ} {c : ℝ} {X K : ℕ} {ws : List ℕ} {q : List ℤ} {B r : ℕ} {C : RC}
    (hF : Loc F c K q B r C.s C.b C.w) (h : regX X K ws q B r C = true) {z : ℝ}
    (h1 : ((C.b : ℝ) - C.w) / 2 ^ C.s ≤ z) (h2 : z ≤ ((C.b : ℝ) + C.w) / 2 ^ C.s) : (X : ℝ) ≤ 2 ^ K * |F (c + z)| := by
  simp only [regX, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, -⟩, -, hK, hs⟩, hl⟩, hE⟩ := h
  have hz : |z| ≤ 1 / 2 := (polOK_spec hF hp h1 h2).1
  have hh : (0 : ℝ) < 2 ^ (K - 40) := by positivity
  have hK1 : (0 : ℝ) < 2 ^ K := by positivity
  have hs0 : (0 : ℝ) < 2 ^ C.s := by positivity
  have g1 := lowL_spec (t := z) (by push_cast; exact h2) C.l (C.b - C.w) hl (by push_cast; exact h1)
  have g2 := shr_err (h := K - 40) hz q
  have g3 := hF _ h1 h2
  have bz : |z| * B ≤ B := mul_le_of_le_one_left (Nat.cast_nonneg _) (hz.trans (by norm_num))
  have g5 := mul_le_mul_of_nonneg_left g1 hh.le
  have a1 := abs_sub_abs_le_abs_sub (2 ^ (K - 40) * ev (shr (K - 40) q) z) (2 ^ K * F (c + z))
  have a2 : |2 ^ (K - 40) * ev (shr (K - 40) q) z - 2 ^ K * F (c + z)| ≤ 2 ^ (K - 40) * 2 + r + B := by
    rw [show 2 ^ (K - 40) * ev (shr (K - 40) q) z - 2 ^ K * F (c + z) =
      -(ev q z - 2 ^ (K - 40) * ev (shr (K - 40) q) z) - (2 ^ K * F (c + z) - ev q z) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith only [g2, g3, bz]
  rw [abs_mul, abs_of_pos hh, abs_mul, abs_of_pos hK1] at a1
  have hE' : X * 2 ^ C.s + (2 ^ (K - 40) * 2 + r + B) * 2 ^ C.s ≤ 2 ^ (K - 40) * C.m * 2 ^ C.s := by
    refine le_trans (Nat.add_le_add_right ?_ _) hE
    rw [mul_comm X]
    refine Nat.mul_le_mul_right _ ?_
    exact (Nat.le_mul_of_pos_left _ (show 0 < erK K C.Er + dC K ws q r from Nat.add_pos_left (Nat.succ_pos _) _)).trans (Nat.le_add_right _ _)
  have hE' := (Nat.cast_le (α := ℝ)).2 hE'
  push_cast at hE'
  have k := le_of_mul_le_mul_right (by linarith only [hE'] : (X + (2 ^ (K - 40) * 2 + r + B) : ℝ) * 2 ^ C.s ≤ 2 ^ (K - 40) * C.m * 2 ^ C.s) hs0
  linarith only [k, a1, a2, g5]

/-- A row next to a zero. -/
private theorem zerOK_low {F : ℝ → ℝ} {c : ℝ} {X K : ℕ} {ws : List ℕ} {q : List ℤ} {B r : ℕ} {C : RC} {us : List (ℕ × ℕ)} {n Er : ℕ} {nc : Bool}
    (hF : Loc F c K q B r C.s C.b C.w) (h : zerOK nc X K ws q B r C us n Er = true) {z : ℝ}
    (h1 : ((C.b : ℝ) - C.w) / 2 ^ C.s ≤ z) (h2 : z ≤ ((C.b : ℝ) + C.w) / 2 ^ C.s)
    (hg : (z = 0 ∧ nc = false) ∨ 1 / 2 ^ n ≤ |z|) : (X : ℝ) ≤ 2 ^ K * |F (c + z)| * 2 ^ n := by
  simp only [zerOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hK0, hK, hs⟩, hl⟩, hw⟩, hct⟩, hz⟩ := h
  obtain ⟨hz2, -⟩ := polOK_spec hF hp h1 h2
  have hK1 : (0 : ℝ) < 2 ^ K := by positivity
  have X0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have n1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have wk : (X : ℝ) ≤ 2 ^ K * |F (c + z)| → (X : ℝ) ≤ 2 ^ K * |F (c + z)| * 2 ^ n := fun h =>
    h.trans (le_mul_of_one_le_right (by positivity) n1)
  have eX : ∀ E : ℕ, X ≤ erK K E * X := fun E => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have q0 : |((q.headD 0 : ℤ) : ℝ)| = ((q.headD 0).natAbs : ℝ) := by rw [Nat.cast_natAbs]; push_cast; rfl
  have g3 := hF _ h1 h2
  rcases hg with ⟨h0, hnc⟩ | hg
  · obtain ⟨-, hE0⟩ := hct.resolve_left (by rw [hnc]; exact Bool.false_ne_true)
    refine wk ?_
    rw [ev_head, h0, add_zero, abs_zero, zero_mul, zero_mul, add_zero, add_zero] at g3
    rw [h0, add_zero]
    have a := abs_sub_abs_le_abs_sub ((q.headD 0 : ℤ) : ℝ) (2 ^ K * F c)
    rw [abs_sub_comm, q0] at a
    have hE' : X + r ≤ (q.headD 0).natAbs := by
      refine le_trans (Nat.add_le_add_right ((eX C.Er).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) _) hE0
    have hE' := (Nat.cast_le (α := ℝ)).2 hE'
    push_cast at hE' a ⊢
    rw [abs_mul, abs_of_pos hK1] at a
    linarith only [a, g3, hE']
  -- `|F|` from the slope
  have hlow : |z| * (2 ^ (K - 40) * C.m - 2 ^ (K - 40) * 2 - B) - (q.headD 0).natAbs - r ≤ 2 ^ K * |F (c + z)| := by
    have g1 := lowL_spec (t := z) (by push_cast; exact h2) C.l (C.b - C.w) hl (by push_cast; exact h1)
    have g2 := shr_err (h := K - 40) hz2 q.tail
    have hh : (0 : ℝ) < 2 ^ (K - 40) := by positivity
    have a0 := abs_sub_abs_le_abs_sub (2 ^ (K - 40) * ev (shr (K - 40) q.tail) z) (ev q.tail z)
    rw [abs_mul, abs_of_pos hh, abs_sub_comm] at a0
    have g5 := mul_le_mul_of_nonneg_left g1 hh.le
    have g6 : (2 : ℝ) ^ (K - 40) * C.m - 2 ^ (K - 40) * 2 ≤ |ev q.tail z| := by linarith only [a0, g2, g5]
    have g7 := mul_le_mul_of_nonneg_left g6 (abs_nonneg z)
    rw [← abs_mul] at g7
    have a1 : |z * ev q.tail z| ≤ 2 ^ K * |F (c + z)| + |z| * B + r + (q.headD 0).natAbs := by
      rw [← q0, ← abs_of_pos hK1, ← abs_mul,
        show z * ev q.tail z = 2 ^ K * F (c + z) - (2 ^ K * F (c + z) - ev q z) - (q.headD 0 : ℤ) by rw [ev_head q]; ring]
      refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      linarith only [g3]
    linarith only [a1, g7]
  have z0 := abs_nonneg z
  have hE0 : ∀ E : ℕ, (0 : ℝ) ≤ E * X := fun E => by positivity
  rcases zerU_spec us _ hw (win_le h1 h2) with hz3 | ⟨u', u, e, hk, z1, z2⟩
  · simp only [zerK, Bool.and_eq_true, decide_eq_true_eq] at hz
    have hk3 : ((q.headD 0).natAbs + r) * 2 ^ n + X + B + 2 ^ (K - 40) * 2 ≤ 2 ^ (K - 40) * C.m := by
      refine le_trans ?_ hz.2
      have b := (eX Er).trans (Nat.mul_le_mul_right X (show erK K Er ≤ erK K Er + eP K C.E + B + 2 by omega))
      have a : ((q.headD 0).natAbs + r) * 2 ^ n ≤ (dC K ws q r * X + (q.headD 0).natAbs + r) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
      omega
    have hE' := (Nat.cast_le (α := ℝ)).2 hk3
    push_cast at hE'
    have o : 1 ≤ |z| * 2 ^ n := by rwa [div_le_iff₀ (by positivity)] at hg
    have hA : (0 : ℝ) ≤ ((q.headD 0).natAbs : ℝ) + r := by positivity
    have p1 := mul_le_mul_of_nonneg_left o hA
    have p2 := mul_le_mul_of_nonneg_left hE' z0
    have p3 := mul_le_mul_of_nonneg_left o X0
    have p4 : |z| * X ≤ 2 ^ K * |F (c + z)| := by linarith only [p1, p2, hlow]
    have p5 := mul_le_mul_of_nonneg_right p4 (by positivity : (0 : ℝ) ≤ 2 ^ n)
    linarith only [p3, p5]
  · refine wk ?_
    simp only [zerK', Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨hk1, -⟩, hk3⟩ := hk
    have hk3 : (X + (q.headD 0).natAbs + r) * 2 ^ C.s + u' * (B + 2 ^ (K - 40) * 2) ≤ u' * (2 ^ (K - 40) * C.m) := by
      refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul_left _ (by omega))) hk3
      have := (eX e).trans (Nat.mul_le_mul_right X (Nat.le_add_right (erK K e) (dC K ws q r)))
      omega
    have hE' := (Nat.cast_le (α := ℝ)).2 hk3
    push_cast at hE'
    have u0 : (0 : ℝ) < u' := by exact_mod_cast hk1
    have o : (u' : ℝ) ≤ |z| * 2 ^ C.s := by rwa [div_le_iff₀ (by positivity)] at z2
    have hA : (0 : ℝ) ≤ (X : ℝ) + (q.headD 0).natAbs + r := by positivity
    have p1 := mul_le_mul_of_nonneg_left o hA
    have p2 := mul_le_mul_of_nonneg_left hE' z0
    have p3 := mul_le_mul_of_nonneg_left hlow u0.le
    refine le_of_mul_le_mul_left ?_ u0
    linarith only [p1, p2, p3]

/-- What a row gives from below. -/
theorem ckP_low {nc : Bool} {K N : ℕ} {ws : List ℕ} {P : PC} (h : ckP nc K N ws P = true) (hK : K = 190) (hg : P.C.g ≤ 64) {z : ℝ}
    (h1 : ((P.C.C.b : ℝ) - P.C.C.w) / 2 ^ P.C.C.s ≤ z) (h2 : z ≤ ((P.C.C.b : ℝ) + P.C.C.w) / 2 ^ P.C.C.s)
    (hn : (z = 0 ∧ nc = false) ∨ 1 / 2 ^ P.C.g ≤ |z|) : 1 / 2 ^ 200 ≤ |jp (P.C.a / 2 ^ P.C.j + z)| := by
  subst hK
  unfold ckP at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i T B r e
  rw [Bool.and_eq_true, force_eq] at h
  have hL : Loc jp (P.C.a / 2 ^ P.C.j) 190 (pull 200 P.D piA T) (4 * B) (r + rD B 200 P.D) P.C.C.s P.C.C.b P.C.C.w :=
    mulLoc (polG_ok e) h.1
  have h := h.2
  rw [rowXC, Bool.and_eq_true] at h
  have n1 : (2 : ℝ) ^ P.C.g ≤ 2 ^ 64 := pow_le_pow_right₀ (by norm_num) hg
  have n0 : (1 : ℝ) ≤ 2 ^ P.C.g := one_le_pow₀ (by norm_num)
  have k : (xJ : ℝ) ≤ 2 ^ 190 * |jp (P.C.a / 2 ^ P.C.j + z)| * 2 ^ P.C.g := by
    by_cases z0 : P.C.z = true
    · have h := h.2
      rw [ite_eq_left z0] at h
      exact zerOK_low hL h h1 h2 hn
    · have h := h.2
      rw [ite_eq_right z0] at h
      exact (regX_low hL h h1 h2).trans (le_mul_of_one_le_right (by positivity) n0)
  have m := k.trans (mul_le_mul_of_nonneg_left n1 (by positivity))
  unfold xJ at m
  push_cast at m
  have := mul_le_mul_of_nonneg_right m (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 254)
  norm_num at this ⊢
  linarith only [this]

theorem chkP_low {K N : ℕ} {T : List (BitVec 64)} {i : ℕ} {P : PC} (h : chkP K N T i P = true) (hK : K = 190) (hg : P.C.g ≤ 64) {a : Binary64}
    (fa : Fin64 a) (h0 : ((bP i).1 : ℝ) ≤ val a) (h1 : val a ≤ (bP i).2) : 1 / 2 ^ 200 ≤ |jp (val a)| := by
  rw [chkP, force_eq, List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id] at h
  split at h
  · exact absurd h Bool.false_ne_true
  rw [Bool.and_eq_true] at h
  obtain ⟨-, vz, z1, z2, hn⟩ := geoOK_spec h.1 fa h0 h1
  have g := ckP_low h.2 hK hg z1 z2 (hn.imp (fun h => ⟨h, rfl⟩) id)
  rwa [vz, add_sub_cancel] at g

theorem chkP0_low {K N : ℕ} {T : List (BitVec 64)} {P : PC} (h : chkP0 K N T P = true) (hK : K = 190) (hg : P.C.g ≤ 64) {a : Binary64}
    (h0 : 1 / 2 ^ P.C.g ≤ val a) (h1 : val a ≤ (bP 0).2) : 1 / 2 ^ 200 ≤ |jp (val a)| := by
  rw [chkP0, force_eq, List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id] at h
  split at h
  · exact absurd h Bool.false_ne_true
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, ha⟩, hb⟩, hu⟩, hq⟩ := h
  have a0 : 0 ≤ val a := le_trans (by positivity) h0
  have hu' := (Rat.cast_le (K := ℝ)).2 hu
  push_cast at hu'
  have hb' : (P.C.C.b : ℝ) ≤ P.C.C.w := by exact_mod_cast hb
  have g := ckP_low hq hK hg (le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith only [hb']) (by positivity)) a0) (h1.trans hu')
    (.inr (by rw [abs_of_nonneg a0]; exact h0))
  rwa [ha, Nat.cast_zero, zero_div, zero_add] at g

end Mathri.Special.Jincpi.F64
