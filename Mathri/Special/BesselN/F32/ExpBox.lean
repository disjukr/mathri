/-
The kernel check of the tables below the transition region (`eBoxOK`). On a box, `x, y ∈ [0, 1]`, the arguments of the program's polynomial
and those of the polynomial with the matrix `Z` (`eJ0`, `eY0` … of `Mathri.Special.BesselN.ExpData`) are

    u = x·(c₀ + c₁·y)/Tᵤ,   t = (t₀ + t₁·y)/Tₜ;   a = q·x/32,   b = (b₀ + b₁·y)/T_b,

and the difference of the two, times `u`, is at most `e/(1000·2^40)·(α·u + β)`: the allowance grows with `1/u = r`, as `|x·f'|` does.
-/
module

public import Mathri.Special.BesselN.F32.TrnCell

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselN FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## Substitutions -/

/-- `T^(l - 1)·p((u + v·x)/T)`, `l` the length of `p`. -/
def cmT (T u v : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => force (cmT T u v p) fun r => add [Int.mul c (Int.pow T p.length)] (mulLin u v r)

theorem cmT_ev {T : ℤ} (hT : (T : ℝ) ≠ 0) (u v : ℤ) (x : ℝ) : ∀ p : List ℤ,
    T * ev1 x (cmT T u v p) = (T : ℝ) ^ p.length * ev1 ((u + v * x) / T) p
  | [] => by simp [cmT, ev1]
  | c :: p => by
    have ih := cmT_ev hT u v x p
    rw [ev1_ev] at ih
    rw [ev1_ev, cmT, force_eq, ev_add, ev_mulLin, ev1, List.length_cons, pow_succ]
    simp only [ev]
    rw [show Int.mul c (Int.pow T p.length) = c * T ^ p.length from rfl]
    push_cast
    have hz : (T : ℝ) * ((u + v * x) / T) = u + v * x := by field_simp
    generalize ((u : ℝ) + v * x) / T = z at *
    linear_combination (u + v * x) * ih - T ^ p.length * ev1 z p * hz

/-- `T^(l - 1)·M(x·(c₀ + c₁·y)/T, y)`. -/
def sbs (T c₀ c₁ : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: M => force2 (sbs T c₀ c₁ M) fun R => smul (Int.pow T M.length) r :: R.map (mulLin c₀ c₁)

private theorem mulLins_ev (c₀ c₁ : ℤ) (x y : ℝ) : ∀ M : List (List ℤ), ev2 x y (M.map (mulLin c₀ c₁)) = (c₀ + c₁ * y) * ev2 x y M
  | [] => by simp [ev2]
  | r :: M => by rw [List.map_cons, ev2, ev2, mulLins_ev c₀ c₁ x y M, ev1_ev, ev1_ev, ev_mulLin]; ring

private theorem smuls_ev (c : ℤ) (x y : ℝ) : ∀ M : List (List ℤ), ev2 x y (M.map (smul c)) = c * ev2 x y M
  | [] => by simp [ev2]
  | r :: M => by rw [List.map_cons, ev2, ev2, smuls_ev c x y M, ev1_ev, ev1_ev, ev_smul]; ring

theorem sbs_ev {T : ℤ} (hT : (T : ℝ) ≠ 0) (c₀ c₁ : ℤ) (x y : ℝ) : ∀ M : List (List ℤ),
    T * ev2 x y (sbs T c₀ c₁ M) = (T : ℝ) ^ M.length * ev2 (x * (c₀ + c₁ * y) / T) y M
  | [] => by simp [sbs, ev2]
  | r :: M => by
    have ih := sbs_ev hT c₀ c₁ x y M
    rw [sbs, force2_eq, ev2, mulLins_ev, ev1_ev, ev_smul, ← ev1_ev, ev2, List.length_cons, pow_succ,
      show Int.pow T M.length = T ^ M.length from rfl]
    push_cast
    have hz : (T : ℝ) * (x * (c₀ + c₁ * y) / T) = x * (c₀ + c₁ * y) := by field_simp
    generalize x * ((c₀ : ℝ) + c₁ * y) / T = z at *
    linear_combination x * (c₀ + c₁ * y) * ih - T ^ M.length * ev2 z y M * hz

/-- `T^(l - 1)·M(q·x/T, y)`. -/
def scR (T q : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: M => force2 (scR T q M) fun R => smul (Int.pow T M.length) r :: R.map (smul q)

theorem scR_ev {T : ℤ} (hT : (T : ℝ) ≠ 0) (q : ℤ) (x y : ℝ) : ∀ M : List (List ℤ),
    T * ev2 x y (scR T q M) = (T : ℝ) ^ M.length * ev2 (q * x / T) y M
  | [] => by simp [scR, ev2]
  | r :: M => by
    have ih := scR_ev hT q x y M
    rw [scR, force2_eq, ev2, smuls_ev, ev1_ev, ev_smul, ← ev1_ev, ev2, List.length_cons, pow_succ,
      show Int.pow T M.length = T ^ M.length from rfl]
    push_cast
    have hz : (T : ℝ) * (q * x / T) = q * x := by field_simp
    generalize (q : ℝ) * x / T = z at *
    linear_combination x * q * ih - T ^ M.length * ev2 z y M * hz

private theorem cmTs_ev {T : ℤ} (hT : (T : ℝ) ≠ 0) (u v : ℤ) (m : ℕ) (x y : ℝ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) →
    T * ev2 x y (M.map (cmT T u v)) = (T : ℝ) ^ m * ev2 x ((u + v * y) / T) M
  | [], _ => by simp [ev2]
  | r :: M, h => by
    have ih := cmTs_ev hT u v m x y M fun r hr => h r (List.mem_cons_of_mem _ hr)
    have e := cmT_ev hT u v y r
    rw [h r List.mem_cons_self] at e
    rw [List.map_cons, ev2, ev2]
    linear_combination e + x * ih

/-! ## The check -/

/-- `p` is `2^120` times the row `r`, whose numbers have the sum of magnitudes at most `2^10`. -/
def intsE (r : List ℕ) (p : List ℤ) : Bool := wordsOK 120 r p && decide (l1 p ≤ 2 ^ 130)

theorem tv_evE (t s : ℝ) : ∀ (R : List (List ℕ)) (N : List (List ℤ)), (List.zipWith intsE R N).all id = true → R.length = N.length →
    2 ^ 120 * tv t s R = ev2 t s N ∧ ∀ r ∈ R, (∀ c ∈ fls r, Fin64 c) ∧ absF (fls r) ≤ 2 ^ 10
  | [], [], _, _ => ⟨by simp [tv, ev2], fun r hr => absurd hr List.not_mem_nil⟩
  | r :: R, p :: N, h, hl => by
    rw [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨i1, i2⟩ := tv_evE t s R N h.2 (by simpa using hl)
    have h1 : intsE r p = true := h.1
    rw [intsE, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨f, w, l⟩ := wordsOK_spec h1.1
    refine ⟨?_, fun q hq => ?_⟩
    · rw [tv, ev2, ev1_ev, ← w s, ← i1]; ring
    · rcases List.mem_cons.1 hq with rfl | hq
      · refine ⟨f, le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 120)⟩
        rw [l, ← pow_add]; exact_mod_cast h1.2
      · exact i2 q hq

/-- The numbers of a box. -/
structure EBox where
  (Tt t₀ t₁ Tb b₀ b₁ Tu c₀ c₁ q : ℤ)

/-- The common scale. -/
def EBox.S (X : EBox) (m : ℕ) (R N : List (List ℤ)) (mz : ℕ) : ℤ × ℤ :=
  (Int.pow X.Tu (R.length - 1) * Int.pow X.Tt (m - 1) * 2 ^ 120, Int.pow 32 (N.length - 1) * Int.pow X.Tb (mz - 1) * 2 ^ 50)

/-- `x·(c₀ + c₁·y)·S₁·s₂` times the difference, `S₁/S₂ = s₁/s₂`. -/
def EBox.D (X : EBox) (s₁ s₂ : ℤ) (N Z : List (List ℤ)) : List (List ℤ) :=
  force2 (sbs X.Tu X.c₀ X.c₁ (N.map (cmT X.Tt X.t₀ X.t₁))) fun A => force2 (scR 32 X.q (Z.map (cmT X.Tb X.b₀ X.b₁))) fun B =>
    [] :: (ad2 (-s₁) (A.map (smul s₂)) B).map (mulLin X.c₀ X.c₁)

/-- The allowance. -/
def EBox.F (X : EBox) (κ α β : ℤ) : List (List ℤ) := [[κ * β * X.Tu], [κ * α * X.c₀, κ * α * X.c₁]]

/-- **The check**: `ws` are the rows of the words, of at most `m`, `Z` has rows of `mz`; the grid has `A × B` boxes, the matrices `n₁` rows
of `m₁`. The scales are divided by their common factor and that of the allowance by `1000·2^40`, as the kernel is slow with numbers that are
multiples of `2^64`. -/
def eBoxOK (X : EBox) (α β e : ℤ) (m mz n₁ m₁ A B : ℕ) (ws : List (List ℕ)) (Z : List (List ℤ)) : Bool :=
  force2 (ws.map fun r => r.map (wz 120)) fun N₀ => force2 (N₀.map (pad m)) fun N =>
    ((List.zipWith intsE ws N₀).all id && N.all (fun r => decide (r.length = m)) && Z.all (fun r => decide (r.length = mz)) &&
      decide (0 < X.Tt ∧ 0 < X.Tb ∧ 0 < X.Tu ∧ 0 < m ∧ 0 < mz ∧ 0 < ws.length ∧ 0 < Z.length ∧ 0 < A ∧ 0 < B ∧
        0 ≤ X.c₀ ∧ 0 ≤ X.c₁ ∧ 0 ≤ α ∧ 0 ≤ β)) &&
    force2 [[(X.S m N Z mz).1, (X.S m N Z mz).2]] fun S => match S with
      | [[S₁, S₂]] => force2 [[Int.ediv S₁ (Int.gcd S₁ S₂), Int.ediv S₂ (Int.gcd S₁ S₂)]] fun s => match s with
        | [[s₁, s₂]] => force2 [[Int.ediv (Int.mul (Int.mul S₁ s₂) e) (1000 * 2 ^ 40)]] fun k => match k with
          | [[κ]] => decide (S₁ * s₂ = S₂ * s₁ ∧ 0 < S₁ * s₂ ∧ κ * (1000 * 2 ^ 40) ≤ S₁ * s₂ * e ∧ S₁ = (X.S m N Z mz).1 ∧ S₂ = (X.S m N Z mz).2) &&
            force2 (nrm n₁ m₁ (X.D s₁ s₂ N Z)) fun D => force2 (nrm n₁ m₁ (X.F κ α β)) fun F =>
              (List.range A).all fun s => (List.range B).all fun r => boxOK n₁ m₁ 1 s A r B F D
          | _ => false
        | _ => false
      | _ => false

/-- The interval `[i, i + 1]/n` of `x` in `[0, 1]`. -/
private theorem part {n : ℕ} (hn : 0 < n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∃ i < n, (i : ℝ) ≤ n * x ∧ n * x ≤ i + 1 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge (⌊n * x⌋₊) n with h | h
  · exact ⟨_, h, Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · have a := Nat.floor_le (by positivity : 0 ≤ (n : ℝ) * x)
      have b : ((n - 1 : ℕ) : ℝ) ≤ ⌊(n : ℝ) * x⌋₊ := by exact_mod_cast (by omega : n - 1 ≤ ⌊(n : ℝ) * x⌋₊)
      exact b.trans a
    · rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
      exact mul_le_of_le_one_right n0.le h1

theorem eBoxOK_spec {X : EBox} {α β e : ℤ} {m mz n₁ m₁ A B : ℕ} {ws : List (List ℕ)} {Z : List (List ℤ)}
    (h : eBoxOK X α β e m mz n₁ m₁ A B ws Z = true) :
    (∀ r ∈ ws, (∀ c ∈ fls r, Fin64 c) ∧ absF (fls r) ≤ 2 ^ 10) ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      let u := x * (X.c₀ + X.c₁ * y) / X.Tu
      1000 * 2 ^ 40 * |u * (tv u ((X.t₀ + X.t₁ * y) / X.Tt) ws - ev2 (X.q * x / 32) ((X.b₀ + X.b₁ * y) / X.Tb) Z / 2 ^ 50)| ≤ e * (α * u + β) := by
  rw [eBoxOK, force2_eq] at h
  set N₀ := ws.map fun r => r.map (wz 120) with hN₀
  simp only [force2_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, l1⟩, l2⟩, t0, b0, u0, m0, z0, w0, n0, A0, B0, cc0, cc1, α0, β0⟩, h2⟩ := h
  have lN : ws.length = N₀.length := by simp [N₀]
  have l1 : ∀ r ∈ N₀.map (pad m), r.length = m := fun r hr => of_decide_eq_true (List.all_eq_true.1 l1 r hr)
  have l2 : ∀ r ∈ Z, r.length = mz := fun r hr => of_decide_eq_true (List.all_eq_true.1 l2 r hr)
  refine ⟨(tv_evE 0 0 _ N₀ h1 lN).2, fun x y x0 x1 y0 y1 => ?_⟩
  intro u
  set N := N₀.map (pad m) with hN
  have lN' : N.length = ws.length := by simp [N, N₀]
  have T0 : (0 : ℝ) < X.Tt := by exact_mod_cast t0
  have Tb0 : (0 : ℝ) < X.Tb := by exact_mod_cast b0
  have U0 : (0 : ℝ) < X.Tu := by exact_mod_cast u0
  set S₁ : ℤ := (X.S m N Z mz).1 with hS₁
  set S₂ : ℤ := (X.S m N Z mz).2 with hS₂
  generalize Int.ediv S₁ (Int.gcd S₁ S₂) = s₁ at h2
  generalize Int.ediv S₂ (Int.gcd S₁ S₂) = s₂ at h2
  generalize Int.ediv (Int.mul (Int.mul S₁ s₂) e) (1000 * 2 ^ 40) = κ at h2
  obtain ⟨⟨hs, hp, hκ, -, -⟩, h2⟩ := h2
  obtain ⟨s, sA, s0, s1⟩ := part A0 x0 x1
  obtain ⟨r, rB, r0, r1⟩ := part B0 y0 y1
  have g := List.all_eq_true.1 (List.all_eq_true.1 h2 s (List.mem_range.2 sA)) r (List.mem_range.2 rB)
  have key := boxOK_spec g (a := x) (b := y) (by exact_mod_cast s0) (by exact_mod_cast s1) (by exact_mod_cast r0) (by exact_mod_cast r1)
  rw [nrm_ev, nrm_ev] at key
  have e1 := (tv_evE u ((X.t₀ + X.t₁ * y) / X.Tt) _ N₀ h1 lN).1
  have e2 := cmTs_ev T0.ne' X.t₀ X.t₁ m u y N l1
  have e3 := sbs_ev U0.ne' X.c₀ X.c₁ x y (N.map (cmT X.Tt X.t₀ X.t₁))
  have e4 := cmTs_ev Tb0.ne' X.b₀ X.b₁ mz (X.q * x / 32) y Z l2
  have e5 := scR_ev (T := 32) (by norm_num) X.q x y (Z.map (cmT X.Tb X.b₀ X.b₁))
  rw [hN, pad2_ev, ← hN, ← e1] at e2
  rw [List.length_map] at e3 e5
  change _ = _ * ev2 u y _ at e3
  rw [show ((32 : ℤ) : ℝ) = 32 by norm_num] at e5
  have pw : ∀ {T : ℝ} {k : ℕ}, 0 < k → T ^ k = T * T ^ (k - 1) := fun {T k} hk => by
    rw [← pow_succ']; congr 1; omega
  have vA : ev2 x y (sbs X.Tu X.c₀ X.c₁ (N.map (cmT X.Tt X.t₀ X.t₁))) = S₁ * tv u ((X.t₀ + X.t₁ * y) / X.Tt) ws := by
    rw [pw (by rw [lN']; exact w0)] at e3
    rw [pw m0] at e2
    have a := mul_left_cancel₀ T0.ne' (e2.trans (by rw [mul_assoc]))
    rw [mul_assoc] at e3
    rw [mul_left_cancel₀ U0.ne' e3, a, hS₁]
    simp only [EBox.S, show ∀ (T : ℤ) k, Int.pow T k = T ^ k from fun _ _ => rfl]
    push_cast; ring
  have vB : ev2 x y (scR 32 X.q (Z.map (cmT X.Tb X.b₀ X.b₁))) * 2 ^ 50 = S₂ * ev2 (X.q * x / 32) ((X.b₀ + X.b₁ * y) / X.Tb) Z := by
    rw [pw n0] at e5
    rw [pw z0] at e4
    have a := mul_left_cancel₀ Tb0.ne' (e4.trans (by rw [mul_assoc]))
    rw [mul_assoc] at e5
    rw [mul_left_cancel₀ (by norm_num) e5, a, hS₂]
    simp only [EBox.S, show ∀ (T : ℤ) k, Int.pow T k = T ^ k from fun _ _ => rfl]
    push_cast; ring
  have S0 : (0 : ℝ) < (S₁ : ℝ) * s₂ := by exact_mod_cast hp
  have hs : (S₁ : ℝ) * s₂ = S₂ * s₁ := by exact_mod_cast hs
  have hκ : (κ : ℝ) * (1000 * 2 ^ 40) ≤ S₁ * s₂ * e := by exact_mod_cast hκ
  have cc0 : (0 : ℝ) ≤ X.c₀ := by exact_mod_cast cc0
  have cc1 : (0 : ℝ) ≤ X.c₁ := by exact_mod_cast cc1
  have α0 : (0 : ℝ) ≤ α := by exact_mod_cast α0
  have β0 : (0 : ℝ) ≤ β := by exact_mod_cast β0
  rw [EBox.D, force2_eq, force2_eq, ev2, mulLins_ev, ad2_ev, smuls_ev, vA] at key
  simp only [EBox.F, ev2, ev1] at key
  have eu : X.Tu * u = x * (X.c₀ + X.c₁ * y) := by simp only [u]; field_simp
  have un : 0 ≤ u := by simp only [u]; positivity
  generalize tv u _ ws = P at *
  generalize ev2 (X.q * x / 32) _ Z = W at *
  generalize ev2 x y (scR _ _ _) = V at *
  have eV : V = S₂ * (W / 2 ^ 50) := by linear_combination (1 / 2 ^ 50) * vB
  have eE : (1 : ℤ) * (0 + x * ((X.c₀ + X.c₁ * y) * (s₂ * (S₁ * P) + ((-s₁ : ℤ) : ℝ) * V))) =
      (S₁ * s₂ * X.Tu) * (u * (P - W / 2 ^ 50)) := by
    rw [eV]; push_cast
    linear_combination (-(S₁ * s₂ * (P - W / 2 ^ 50))) * eu + x * (X.c₀ + X.c₁ * y) * (W / 2 ^ 50) * hs
  rw [eE, abs_mul, abs_of_pos (mul_pos S0 U0)] at key
  push_cast at key
  have k2 : S₁ * s₂ * X.Tu * |u * (P - W / 2 ^ 50)| ≤ κ * ((α * u + β) * X.Tu) :=
    key.trans (le_of_eq (by linear_combination (-(κ * α)) * eu))
  have k3 := mul_le_mul_of_nonneg_right hκ (by positivity : 0 ≤ (α * u + β) * X.Tu)
  refine le_of_mul_le_mul_left ?_ (mul_pos S0 U0)
  linarith only [mul_le_mul_of_nonneg_left k2 (by norm_num : (0 : ℝ) ≤ 1000 * 2 ^ 40), k3]

end Mathri.Special.BesselN.F32
