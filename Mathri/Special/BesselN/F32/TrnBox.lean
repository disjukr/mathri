/-
Two polynomials with integer coefficients on a box of `[0, 1]²` (`boxOK`): `|G·E| ≤ F` if it holds for each pair of their Bernstein
coefficients there (`Mathri.Special.BesselN.Box`).
-/
module

public import Mathri.Special.BesselN.F32.OscCell

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.Special.BesselN

/-- A form in `α₂, β₂` whose coefficients are forms in `α₁, β₁`. -/
noncomputable def hv2 (α₁ β₁ α₂ β₂ : ℝ) (R : List (List ℤ)) : ℝ := hv α₂ β₂ (R.map fun c => hv α₁ β₁ (castL c))

/-- The coefficients of `M`, with rows of `m`, on `a` in `[l₁, l₁ + 1]/D₁` and `b` in `[l₂, l₂ + 1]/D₂`. -/
def bx (m : ℕ) (l₁ D₁ l₂ D₂ : ℤ) (M : List (List ℤ)) : List (List ℤ) :=
  force2 (M.map fun r => bernF l₂ (l₂ + 1) D₂ r fun h _ => h) fun R => force2 (cols m R) fun C =>
    C.map fun c => bernF l₁ (l₁ + 1) D₁ c fun h _ => h

private theorem sh_bern {lo hi D : ℤ} {a b : ℝ} (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) →
    ((hi : ℝ) - lo) * D * sh a (hi - D * b) (D * b - lo) (M.map fun r => (bern lo hi D r).1) = (((hi : ℝ) - lo) * D) ^ m * ev2 a b M
  | [], _ => by simp [sh, ev2]
  | r :: M, h => by
    have ih := sh_bern (lo := lo) (hi := hi) (D := D) (a := a) (b := b) m M fun r hr => h r (List.mem_cons_of_mem _ hr)
    have e := (bern_hv (x := b) (lo := lo) (hi := hi) (D := D) rfl rfl r).2
    rw [h r List.mem_cons_self] at e
    rw [List.map_cons, sh, ev2]
    linear_combination e + a * ih

private theorem hv_smul (c α β : ℝ) (f g : List ℤ → ℝ) : ∀ l : List (List ℤ), (∀ r ∈ l, f r = c * g r) →
    hv α β (l.map f) = c * hv α β (l.map g)
  | [], _ => by simp [hv]
  | r :: l, h => by
    have ih := hv_smul c α β f g l fun r hr => h r (List.mem_cons_of_mem _ hr)
    rw [List.map_cons, List.map_cons, hv, hv, ih, h r List.mem_cons_self, List.length_map, List.length_map]; ring

theorem bx_ev {m : ℕ} {l₁ D₁ l₂ D₂ : ℤ} {M : List (List ℤ)} (hM : ∀ r ∈ M, r.length = m) (a b : ℝ) :
    (D₂ : ℝ) * (D₁ * hv2 (l₁ + 1 - D₁ * a) (D₁ * a - l₁) (l₂ + 1 - D₂ * b) (D₂ * b - l₂) (bx m l₁ D₁ l₂ D₂ M)) =
      (D₂ : ℝ) ^ m * ((D₁ : ℝ) ^ M.length * ev2 a b M) := by
  have e := sh_bern (lo := l₂) (hi := l₂ + 1) (D := D₂) (a := a) (b := b) m M hM
  have hR : ∀ r ∈ M.map (fun r => (bern l₂ (l₂ + 1) D₂ r).1), r.length = m := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    rw [(bern_length _ _ _ s).1, hM s hs]
  have c := cols_hv a ((l₂ + 1 : ℤ) - D₂ * b) (D₂ * b - l₂) m _ hR
  have lc := cols_len m _ hR
  rw [List.length_map] at lc
  rw [← c] at e
  simp only [bx, force2_eq, bernF_eq]
  set C := cols m (M.map fun r => (bern l₂ (l₂ + 1) D₂ r).1)
  have k : hv ((l₂ + 1 : ℤ) - D₂ * b) (D₂ * b - l₂) (C.map fun c => D₁ * hv (l₁ + 1 - D₁ * a) (D₁ * a - l₁) (castL (bern l₁ (l₁ + 1) D₁ c).1)) =
      (D₁ : ℝ) ^ M.length * hv ((l₂ + 1 : ℤ) - D₂ * b) (D₂ * b - l₂) (C.map (ev1 a)) := by
    refine hv_smul _ _ _ _ _ C fun r hr => ?_
    have := (bern_hv (x := a) (lo := l₁) (hi := l₁ + 1) (D := D₁) rfl rfl r).2
    rw [lc r hr] at this
    push_cast at this
    rw [show ((l₁ : ℝ) + 1 - l₁) * D₁ = D₁ by ring] at this
    exact this
  have k2 := hv_smul D₁ ((l₂ + 1 : ℤ) - D₂ * b) (D₂ * b - l₂)
    (fun c => D₁ * hv (l₁ + 1 - D₁ * a) (D₁ * a - l₁) (castL (bern l₁ (l₁ + 1) D₁ c).1))
    (fun c => hv (l₁ + 1 - D₁ * a) (D₁ * a - l₁) (castL (bern l₁ (l₁ + 1) D₁ c).1)) C fun r _ => rfl
  rw [k2] at k
  rw [hv2, List.map_map]
  push_cast at e k
  rw [show ((l₂ : ℝ) + 1 - l₂) * D₂ = D₂ by ring] at e
  simp only [Function.comp_def]
  rw [k]
  linear_combination (D₁ : ℝ) ^ M.length * e

/-! ## The same in one number

The coefficients are the digits of one number to a base `Y`, twice a bound of their size, and Horner's rule gives it in a few products:
this is what the kernel computes. -/

/-- `bern`, its two lists as numbers to the base `X`: `u = lo + hi·X`, `w = D + D·X`. -/
def bp (u w : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | c :: p => (c * (bp u w p).2 + u * (bp u w p).1, w * (bp u w p).2)

/-- `bp` for the kernel. -/
def bpF {α : Type} (u w : ℤ) : List ℤ → (ℤ → ℤ → α) → α
  | [], k => k 0 1
  | c :: p, k => bpF u w p fun h s => forceZ (Int.add (Int.mul c s) (Int.mul u h)) fun h' => forceZ (Int.mul w s) fun s' => k h' s'

theorem bpF_eq {α : Type} (u w : ℤ) : ∀ (p : List ℤ) (k : ℤ → ℤ → α), bpF u w p k = k (bp u w p).1 (bp u w p).2
  | [], _ => rfl
  | c :: p, k => by rw [bpF, bpF_eq u w p]; simp only [forceZ_eq]; rfl

private theorem evI_mulL (p q X : ℤ) : ∀ (l : List ℤ) (c : ℤ), evI X (mulL p q c l) = c + (p + q * X) * evI X l
  | [], c => by simp [mulL, evI]
  | h :: t, c => by rw [mulL_cons, evI, evI_mulL p q X t, evI]; ring

private theorem evI_axL (c X : ℤ) : ∀ s l : List ℤ, s.length = l.length → evI X (axL c s l) = c * evI X s + evI X l
  | [], [], _ => by simp [axL, evI]
  | x :: s, y :: l, h => by
    have := evI_axL c X s l (by simpa using h)
    rw [axL] at this
    rw [axL, List.zipWith_cons_cons, evI, this, evI, evI, show Int.add (Int.mul c x) y = c * x + y from rfl]; ring

theorem bp_eq (lo hi D X : ℤ) : ∀ p : List ℤ, bp (lo + hi * X) (D + D * X) p = (evI X (bern lo hi D p).1, evI X (bern lo hi D p).2)
  | [] => by simp [bp, bern, evI]
  | c :: p => by
    obtain ⟨l1, l2⟩ := bern_length lo hi D p
    rw [bp, bp_eq lo hi D X p, bern, evI_axL _ _ _ _ (by rw [l2, mulL_length, l1]), evI_mulL, evI_mulL, zero_add, zero_add]

private theorem bp_two (u w : ℤ) : ∀ p : List ℤ, (bp u w p).2 = w ^ p.length
  | [] => by simp [bp]
  | c :: p => by rw [bp, bp_two u w p, List.length_cons, pow_succ']

/-- A combination of the columns. -/
private theorem bp_cols (u w Z : ℤ) (m : ℕ) : ∀ R : List (List ℤ), (∀ r ∈ R, r.length = m) →
    evI Z ((cols m R).map fun c => (bp u w c).1) = (bp u w (R.map (evI Z))).1
  | [], _ => by
    rw [cols]
    clear * -
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.map_cons, evI, ih]; simp [bp]
  | r :: R, h => by
    have hR := fun r hr => h r (List.mem_cons_of_mem _ hr)
    have ih := bp_cols u w Z m R hR
    have lc := cols_len m R hR
    have z : ∀ (r : List ℤ) (C : List (List ℤ)), r.length = C.length → (∀ c ∈ C, c.length = R.length) →
        evI Z ((List.zipWith List.cons r C).map fun c => (bp u w c).1) = evI Z r * w ^ R.length + u * evI Z (C.map fun c => (bp u w c).1) := by
      intro r
      induction r with
      | nil => intro C hC _; cases C with
        | nil => simp [evI]
        | cons => simp at hC
      | cons x r ir =>
        intro C hC hl
        cases C with
        | nil => simp at hC
        | cons c C =>
          have := ir C (by simpa using hC) fun c hc => hl c (List.mem_cons_of_mem _ hc)
          rw [List.zipWith_cons_cons, List.map_cons, evI, this, List.map_cons, evI, evI, bp, bp_two, hl c List.mem_cons_self]; ring
    rw [cols, z _ _ (by rw [h r List.mem_cons_self, cols_length m R hR]) lc, ih, List.map_cons, bp, bp_two, List.length_map]

private theorem evI_append (Y : ℤ) : ∀ p q : List ℤ, evI Y (p ++ q) = evI Y p + Y ^ p.length * evI Y q
  | [], q => by simp [evI]
  | c :: p, q => by rw [List.cons_append, evI, evI_append Y p q, evI, List.length_cons]; ring

private theorem evI_flat (Y : ℤ) (n : ℕ) : ∀ L : List (List ℤ), (∀ l ∈ L, l.length = n) → evI Y L.flatten = evI (Y ^ n) (L.map (evI Y))
  | [], _ => rfl
  | l :: L, h => by
    rw [List.flatten_cons, evI_append, evI_flat Y n L fun x hx => h x (List.mem_cons_of_mem _ hx), h l List.mem_cons_self, List.map_cons, evI]

/-- The digits of `W` to the base `2H` are less than `H`, and there are at most `k`. -/
def dgOK (H : ℕ) : ℕ → ℕ → Bool
  | 0, W => Nat.beq W 0
  | k + 1, W => Nat.blt (W % (2 * H)) H && dgOK H k (W / (2 * H))

/-- `dgOK` for the kernel. -/
def dgF (H Y : ℕ) : ℕ → ℕ → Bool
  | 0, W => Nat.beq W 0
  | k + 1, W => forceN W fun W => Nat.blt (Nat.mod W Y) H && dgF H Y k (Nat.div W Y)

theorem dgF_eq (H : ℕ) : ∀ k W : ℕ, dgF H (2 * H) k W = dgOK H k W
  | 0, _ => rfl
  | k + 1, W => by rw [dgF, forceN_eq, dgF_eq H k]; rfl

theorem dg_nonneg {H : ℕ} (hH : 0 < H) : ∀ (L : List ℤ) (W : ℕ), dgOK H L.length W = true → (∀ x ∈ L, |x| < H) → (W : ℤ) = evI ((2 * H : ℕ) : ℤ) L →
    ∀ x ∈ L, 0 ≤ x
  | [], _, _, _, _, x, hx => absurd hx List.not_mem_nil
  | c :: L, W, h, hb, e, x, hx => by
    rw [List.length_cons, dgOK, Bool.and_eq_true] at h
    have h1 : W % (2 * H) < H := by simpa [Nat.blt] using h.1
    have hc := abs_lt.1 (hb c List.mem_cons_self)
    rw [evI] at e
    have m1 := Nat.div_add_mod W (2 * H)
    generalize W % (2 * H) = r at *
    generalize W / (2 * H) = d at *
    have e2 : ((2 * H : ℕ) : ℤ) * (d - evI ((2 * H : ℕ) : ℤ) L) = c - r := by
      have : ((2 * H : ℕ) : ℤ) * d + r = W := by exact_mod_cast m1
      linear_combination this + e
    have e3 : (d : ℤ) = evI ((2 * H : ℕ) : ℤ) L := by
      by_contra hne
      have hne : (d : ℤ) - evI ((2 * H : ℕ) : ℤ) L ≠ 0 := sub_ne_zero.2 hne
      have k1 := Int.one_le_abs hne
      have k2 : ((2 * H : ℕ) : ℤ) ≤ |c - r| := by
        rw [← e2, abs_mul, Nat.abs_cast]; exact le_mul_of_one_le_right (Int.natCast_nonneg _) k1
      have : |c - (r : ℤ)| < ((2 * H : ℕ) : ℤ) := by rw [abs_lt]; push_cast; constructor <;> omega
      exact absurd k2 (not_le.2 this)
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [e3, sub_self, mul_zero] at e2; omega
    · exact dg_nonneg hH L d h.2 (fun x hx => hb x (List.mem_cons_of_mem _ hx)) e3 x hx

/-! ## The size of the coefficients -/

/-- `Σ |c|`. -/
def l1M : List (List ℤ) → ℕ
  | [] => 0
  | r :: M => l1 r + l1M M

private theorem l1_cons (c : ℤ) (p : List ℤ) : l1 (c :: p) = c.natAbs + l1 p := rfl

private theorem mem_l1 : ∀ (l : List ℤ), ∀ x ∈ l, x.natAbs ≤ l1 l
  | [], x, hx => absurd hx List.not_mem_nil
  | c :: l, x, hx => by
    rw [l1_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := mem_l1 l x hx; omega

private theorem l1_mulL (p q : ℤ) : ∀ (l : List ℤ) (c : ℤ), l1 (mulL p q c l) ≤ c.natAbs + (p.natAbs + q.natAbs) * l1 l
  | [], c => by simp [mulL, l1]
  | h :: t, c => by
    have := l1_mulL p q t (q * h)
    have a := Int.natAbs_add_le c (p * h)
    rw [Int.natAbs_mul] at this a
    rw [mulL_cons, l1_cons, l1_cons, mul_add, add_mul]
    linarith only [this, a]

private theorem l1_axL (c : ℤ) : ∀ s l : List ℤ, l1 (axL c s l) ≤ c.natAbs * l1 s + l1 l
  | [], l => by simp [axL, l1]
  | _ :: _, [] => by simp [axL, l1]
  | x :: s, y :: l => by
    have := l1_axL c s l
    rw [axL] at this
    have a := Int.natAbs_add_le (c * x) y
    rw [Int.natAbs_mul] at a
    rw [axL, List.zipWith_cons_cons, l1_cons, l1_cons, l1_cons, show Int.add (Int.mul c x) y = c * x + y from rfl, mul_add]
    linarith only [this, a]

private theorem l1_bern {lo hi D : ℤ} (h : lo.natAbs + hi.natAbs ≤ 2 * D.natAbs) (hD : 1 ≤ D.natAbs) : ∀ p : List ℤ,
    l1 (bern lo hi D p).1 ≤ (2 * D.natAbs) ^ p.length * l1 p ∧ l1 (bern lo hi D p).2 ≤ (2 * D.natAbs) ^ p.length
  | [] => by simp [bern, l1]
  | c :: p => by
    obtain ⟨a, b⟩ := l1_bern h hD p
    have s1 := l1_axL c (bern lo hi D p).2 (mulL lo hi 0 (bern lo hi D p).1)
    have s2 := l1_mulL lo hi (bern lo hi D p).1 0
    have s3 := l1_mulL D D (bern lo hi D p).2 0
    rw [Int.natAbs_zero, zero_add] at s2 s3
    rw [← two_mul] at s3
    have t2 := s2.trans (Nat.mul_le_mul h a)
    have t3 := s3.trans (Nat.mul_le_mul_left _ b)
    have t1 := Nat.mul_le_mul_left c.natAbs b
    simp only [bern]
    rw [List.length_cons, pow_succ', l1_cons]
    refine ⟨?_, t3⟩
    have k := Nat.mul_le_mul_right (c.natAbs * (2 * D.natAbs) ^ p.length) (by omega : 1 ≤ 2 * D.natAbs)
    calc _ ≤ _ := s1
      _ ≤ 1 * (c.natAbs * (2 * D.natAbs) ^ p.length) + 2 * D.natAbs * ((2 * D.natAbs) ^ p.length * l1 p) := by rw [one_mul]; exact Nat.add_le_add t1 t2
      _ ≤ 2 * D.natAbs * (c.natAbs * (2 * D.natAbs) ^ p.length) + 2 * D.natAbs * ((2 * D.natAbs) ^ p.length * l1 p) := Nat.add_le_add_right k _
      _ = _ := by ring

private theorem l1M_cols (m : ℕ) : ∀ R : List (List ℤ), (∀ r ∈ R, r.length = m) → l1M (cols m R) = l1M R
  | [], _ => by
    rw [cols]
    clear * -
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ]; show 0 + l1M (List.replicate m []) = 0; rw [ih]; rfl
  | r :: R, h => by
    have hR := fun r hr => h r (List.mem_cons_of_mem _ hr)
    have z : ∀ (r : List ℤ) (C : List (List ℤ)), r.length = C.length → l1M (List.zipWith List.cons r C) = l1 r + l1M C := by
      intro r
      induction r with
      | nil => intro C hC; cases C with
        | nil => rfl
        | cons => simp at hC
      | cons x r ir =>
        intro C hC
        cases C with
        | nil => simp at hC
        | cons c C =>
          rw [List.zipWith_cons_cons, l1M, ir C (by simpa using hC), l1M, l1_cons, l1_cons]; ring
    rw [cols, z _ _ (by rw [h r List.mem_cons_self, cols_length m R hR]), l1M_cols m R hR, l1M]

private theorem l1M_map {K : ℕ} {f : List ℤ → List ℤ} : ∀ M : List (List ℤ), (∀ r ∈ M, l1 (f r) ≤ K * l1 r) → l1M (M.map f) ≤ K * l1M M
  | [], _ => by simp [l1M]
  | r :: M, h => by
    have := l1M_map M fun r hr => h r (List.mem_cons_of_mem _ hr)
    have k := h r List.mem_cons_self
    rw [List.map_cons, l1M, l1M, mul_add]; exact Nat.add_le_add k this

private theorem mem_l1M : ∀ (M : List (List ℤ)), ∀ r ∈ M, l1 r ≤ l1M M
  | [], r, hr => absurd hr List.not_mem_nil
  | s :: M, r, hr => by
    rw [l1M]
    rcases List.mem_cons.1 hr with rfl | hr
    · omega
    · have := mem_l1M M r hr; omega

/-! ## The check -/

/-- `n` rows of `m`. -/
def shp (n m : ℕ) (M : List (List ℤ)) : Bool := decide (M.length = n) && M.all fun r => decide (r.length = m)

/-- `0 ≤ M` in the box `[s, s + 1]/A × [r, r + 1]/B`, for `n` rows of `m`. -/
def nnB (n m : ℕ) (s A r B : ℤ) (M : List (List ℤ)) : Bool :=
  decide (0 ≤ s ∧ s + 1 ≤ A ∧ 0 ≤ r ∧ r + 1 ≤ B) && shp n m M &&
    forceN (2 ^ (Nat.log2 ((2 * A.natAbs) ^ n * ((2 * B.natAbs) ^ m * l1M M)) + 1)) fun H => forceN (Nat.mul 2 H) fun Y =>
      forceZ ((Y : ℤ) ^ n) fun Z => forceZ (r + (r + 1) * Z) fun u₂ => forceZ (B + B * Z) fun w₂ =>
        force (M.map fun r => bpF u₂ w₂ r fun h _ => h) fun R => forceZ (s + (s + 1) * Y) fun u₁ => forceZ (A + A * Y) fun w₁ =>
          bpF u₁ w₁ R fun W _ => decide (0 ≤ W) && dgF H Y (m * n) W.toNat

theorem nnB_spec {n m : ℕ} {s A r B : ℤ} {M : List (List ℤ)} (h : nnB n m s A r B M = true) {a b : ℝ}
    (a0 : (s : ℝ) ≤ A * a) (a1 : A * a ≤ s + 1) (b0 : (r : ℝ) ≤ B * b) (b1 : B * b ≤ r + 1) : 0 ≤ ev2 a b M := by
  simp only [nnB, forceN_eq, forceZ_eq, force_eq, bpF_eq, Bool.and_eq_true, decide_eq_true_eq, shp, show ∀ x, Nat.mul 2 x = 2 * x from fun _ => rfl,
    dgF_eq] at h
  obtain ⟨⟨⟨s0, sA, r0, rB⟩, lM, hM⟩, W0, h⟩ := h
  have hM : ∀ r ∈ M, r.length = m := fun r hr => of_decide_eq_true (List.all_eq_true.1 hM r hr)
  set K := (2 * A.natAbs) ^ n * ((2 * B.natAbs) ^ m * l1M M) with hK
  set H := 2 ^ (Nat.log2 K + 1) with hH
  have KH : K < H := Nat.lt_log2_self
  have H0 : 0 < H := by positivity
  set R := M.map fun x => (bern r (r + 1) B x).1 with hR'
  have hR : ∀ x ∈ R, x.length = m := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [(bern_length _ _ _ y).1, hM y hy]
  have lc := cols_len m _ hR
  have lR : R.length = n := by rw [hR', List.length_map, lM]
  rw [lR] at lc
  have eb : bx m s A r B M = (cols m R).map fun c => (bern s (s + 1) A c).1 := by simp only [bx, force2_eq, bernF_eq]; rfl
  have lb : ∀ l ∈ bx m s A r B M, l.length = n := by
    intro l hl
    rw [eb] at hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    rw [(bern_length _ _ _ y).1, lc y hy]
  have lf : (bx m s A r B M).flatten.length = m * n := by
    rw [List.length_flatten, List.map_congr_left (g := fun _ => n) lb, eb, List.map_const', List.sum_replicate, List.length_map,
      cols_length m R hR, smul_eq_mul]
  have sz : l1M (bx m s A r B M) ≤ K := by
    rw [eb]
    refine (l1M_map (K := (2 * A.natAbs) ^ n) _ fun c hc => ?_).trans (Nat.mul_le_mul_left _ ?_)
    · have := (l1_bern (lo := s) (hi := s + 1) (D := A) (by omega) (by omega) c).1
      rwa [lc c hc] at this
    · rw [l1M_cols m R hR, hR']
      refine l1M_map M fun c hc => ?_
      have := (l1_bern (lo := r) (hi := r + 1) (D := B) (by omega) (by omega) c).1
      rwa [hM c hc] at this
  have ev : evI ((2 * H : ℕ) : ℤ) (bx m s A r B M).flatten =
      (bp (s + (s + 1) * ((2 * H : ℕ) : ℤ)) (A + A * ((2 * H : ℕ) : ℤ))
        (M.map fun x => (bp (r + (r + 1) * ((2 * H : ℕ) : ℤ) ^ n) (B + B * ((2 * H : ℕ) : ℤ) ^ n) x).1)).1 := by
    rw [evI_flat _ n _ lb, eb, List.map_map]
    have e1 : ((cols m R).map ((evI ((2 * H : ℕ) : ℤ)) ∘ fun c => (bern s (s + 1) A c).1)) =
        (cols m R).map fun c => (bp (s + (s + 1) * ((2 * H : ℕ) : ℤ)) (A + A * ((2 * H : ℕ) : ℤ)) c).1 :=
      List.map_congr_left fun c _ => by rw [bp_eq]; rfl
    rw [e1, bp_cols _ _ _ m R hR, hR', List.map_map]
    congr 2
    exact List.map_congr_left fun c _ => by rw [bp_eq]; rfl
  have nn := dg_nonneg H0 (bx m s A r B M).flatten _ (by rw [lf]; exact h) (fun x hx => by
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
    have := mem_l1 l x hx
    have := mem_l1M _ l hl
    rw [Int.abs_eq_natAbs]; omega) (by rw [Int.toNat_of_nonneg W0, ev])
  have hv0 : 0 ≤ hv2 (s + 1 - A * a) (A * a - s) (r + 1 - B * b) (B * b - r) (bx m s A r B M) := by
    refine hv_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b0) _ fun y hy => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
    refine hv_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a0) _ fun z hz => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
    exact_mod_cast nn c (List.mem_flatten.2 ⟨l, hl, hc⟩)
  have e := bx_ev (l₁ := s) (D₁ := A) (l₂ := r) (D₂ := B) hM a b
  have hA : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hB : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  refine nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (a := (B : ℝ) ^ m) ?_ (by positivity)) (by positivity : 0 < (A : ℝ) ^ M.length)
  rw [← e]; positivity

/-- `|G·E| ≤ F` in the box `[s, s + 1]/A × [r, r + 1]/B`. -/
def boxOK (n m : ℕ) (G s A r B : ℤ) (F E : List (List ℤ)) : Bool := nnB n m s A r B (ad2 G F E) && nnB n m s A r B (ad2 (-G) F E)

theorem boxOK_spec {n m : ℕ} {G s A r B : ℤ} {F E : List (List ℤ)} (h : boxOK n m G s A r B F E = true) {a b : ℝ}
    (a0 : (s : ℝ) ≤ A * a) (a1 : A * a ≤ s + 1) (b0 : (r : ℝ) ≤ B * b) (b1 : B * b ≤ r + 1) : |G * ev2 a b E| ≤ ev2 a b F := by
  rw [boxOK, Bool.and_eq_true] at h
  have h1 := nnB_spec h.1 a0 a1 b0 b1
  have h2 := nnB_spec h.2 a0 a1 b0 b1
  rw [ad2_ev] at h1 h2
  push_cast at h2
  exact abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩

end Mathri.Special.BesselN.F32
