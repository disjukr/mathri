/-
The distance of a binary64 number of a binade to the zeros of the asymptotic form (`Mathri.Special.BesselJ.Blocks`), in chunks: a chunk
is the blocks from the `k₀`-th zero on, and finds its own start (`chunk`). `Cov` is what the chunks of a binade add up to.
-/
module

public import Mathri.Special.BesselJ.Blocks

@[expose] public section

namespace Mathri.Special.BesselJ.Blocks

open Mathri.Poly Mathri.Special.BesselJ

/-- The constants of a binade, for `x ∈ [2^e, 2^(e+1))`: the phase `p` with its sign, the steps `i₀` of an iteration, `A` about the
distance `τ` of two zeros and `o` about the first, `M` the spacing of the numbers, `H` the distance shown, all in units of `2^-Q`. -/
structure Bn where
  Q : ℕ
  p : List ℕ
  s : Bool
  i : ℕ
  e : ℕ
  A : ℕ
  o : ℕ
  M : ℕ
  S : ℕ
  H : ℕ
  C : ℕ
  dv : ℕ
  e3 : ℕ

/-- `Cst` as a check. -/
def Bn.ok (b : Bn) : Bool :=
  coefOK b.Q b.p && decide ((bnd (altZ b.p)).2 ≤ 2 ^ b.Q) && Nat.ble 4 b.e &&
  Nat.ble (b.p.headD 0 * (b.S + 1) ^ 2 * 2 ^ 7) (b.dv * (4 * 2 ^ (3 * b.e) * 2 ^ (2 * b.Q))) &&
  Nat.ble (b.p.tail.headD 0 + 2 ^ (3 * b.e)) (b.e3 * 2 ^ (3 * b.e)) && !b.p.isEmpty

theorem Bn.cst {b : Bn} (h : b.ok = true) : Cst b.Q b.p b.e b.S b.dv b.e3 := by
  simp only [Bn.ok, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun e => by rw [e] at h6; simp at h6⟩

/-- The blocks `l` from the `k₀`-th zero on, near `X₀`, with the slope `a`. -/
def chunk (b : Bn) (k₀ X₀ a : ℕ) (l : List ℕ) : Bool :=
  Nat.ble (k₀ + l.sum + 258) b.C && Nat.ble (2 ^ (b.Q + b.e)) X₀ && forceN (k₀ * b.A + b.o) fun z =>
    solveN b.Q (2 ^ (2 * b.Q)) b.p b.s (2 ^ (b.Q + b.e)) z (fun X d => forceN (Nat.shiftRight d (2 * b.e) + b.C) fun E =>
      blocks b.Q (2 ^ (2 * b.Q)) b.p b.s b.i b.e (2 ^ (b.Q + b.e)) b.A b.M b.S b.H b.C b.dv b.e3 l z X a E) 0 X₀

/-- No number of the binade is within `H` of the zeros `k₀, …, k₁ - 1`; the zeros are at `Z + kτ`. -/
def Cov (b : Bn) (τ Z : ℝ) (k₀ k₁ : ℕ) : Prop :=
  ∀ k, k₀ ≤ k → k < k₁ → ∀ (x : ℝ) (j : ℕ), 2 ^ b.e ≤ x → 2 ^ b.Q * x = j * b.M →
    (b.H : ℝ) ≤ |2 ^ b.Q * x + sg b.s * phi b.p x - (Z + k * τ)|

theorem Cov.add {b : Bn} {τ Z : ℝ} {k₀ k₁ k₂ : ℕ} (h : Cov b τ Z k₀ k₁) (h' : Cov b τ Z k₁ k₂) : Cov b τ Z k₀ k₂ := fun k a c =>
  (lt_or_ge k k₁).elim (h k a) fun g => h' k g c

theorem chunk_spec {b : Bn} (hb : b.ok = true) {τ Z : ℝ} (hτ : |τ - b.A| ≤ 1) (hZ : |Z - b.o| ≤ 1) {k₀ k₁ X₀ a : ℕ} {l : List ℕ}
    (h : chunk b k₀ X₀ a l = true) (hk : k₁ ≤ k₀ + l.sum) : Cov b τ Z k₀ k₁ := by
  have c := Bn.cst hb
  simp only [chunk, forceN_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  obtain ⟨X, d, hX, h, hs⟩ := solveN_spec c.p0 c.bn c.he h2 h
  intro k a1 a2 x j hx hj
  have hZ' : |(Z + k₀ * τ) - (k₀ * b.A + b.o : ℕ)| ≤ (k₀ : ℝ) + 1 := by
    rw [show Z + k₀ * τ - ((k₀ * b.A + b.o : ℕ) : ℝ) = (Z - b.o) + k₀ * (τ - b.A) by push_cast; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)]
    have := mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)
    linarith only [hZ, this]
  have hE : |(X : ℝ) + sg b.s * phi b.p ((X : ℝ) / 2 ^ b.Q) - (Z + k₀ * τ)| ≤ ((Nat.shiftRight d (2 * b.e) + b.C : ℕ) : ℝ) := by
    have g1 := (shr_real d (2 * b.e)).1
    have g2 : (k₀ : ℝ) + 258 ≤ b.C := by exact_mod_cast (by omega : k₀ + 258 ≤ b.C)
    rw [show (X : ℝ) + sg b.s * phi b.p ((X : ℝ) / 2 ^ b.Q) - (Z + k₀ * τ) =
      ((X : ℝ) + sg b.s * phi b.p ((X : ℝ) / 2 ^ b.Q) - (k₀ * b.A + b.o : ℕ)) - ((Z + k₀ * τ) - (k₀ * b.A + b.o : ℕ)) by ring]
    refine (abs_sub _ _).trans ?_
    push_cast at hs hZ' ⊢; linarith only [hs, hZ', g1, g2]
  have r := blocks_spec c hτ hx hj l _ _ _ _ k₀ (Z + k₀ * τ) h hZ' h1 hX hE (k - k₀) (by omega)
  rwa [show Z + k₀ * τ + ((k - k₀ : ℕ) : ℝ) * τ = Z + k * τ by rw [Nat.cast_sub a1]; ring] at r

/-! ## The ends of the binade -/

/-- The zeros before `k₀` are below `lo` and those from `k₁` on above `2^(e+1)`, with the distance. -/
def edges (b : Bn) (lo k₀ k₁ : ℕ) : Bool :=
  Nat.ble (2 ^ b.e) lo &&
  (forceN (phiN b.Q (2 ^ (2 * b.Q)) b.p (lo * 2 ^ b.Q)) fun f =>
    Nat.ble (b.o + k₀ * b.A + k₀ + 2 + b.H + 256 + bif b.s then 0 else f) (lo * 2 ^ b.Q + b.A + bif b.s then f else 0)) &&
  (forceN (phiN b.Q (2 ^ (2 * b.Q)) b.p (2 ^ (b.e + 1) * 2 ^ b.Q)) fun f =>
    Nat.ble (2 ^ (b.e + 1) * 2 ^ b.Q + 256 + b.H + k₁ + 1 + bif b.s then f else 0) (b.o + k₁ * b.A + bif b.s then 0 else f))

theorem phi_mono {b : Bn} (hb : b.ok = true) {x y : ℝ} (hx : 2 ^ b.e ≤ x) (h : x ≤ y) :
    2 ^ b.Q * x + sg b.s * phi b.p x ≤ 2 ^ b.Q * y + sg b.s * phi b.p y := by
  have k := phi_lip (Bn.cst hb).bn (Bn.cst hb).he (hx.trans h) hx
  rw [abs_of_nonneg (sub_nonneg.2 h)] at k
  have k' : 2 ^ b.Q * (y - x) / 2 ^ (2 * b.e) ≤ 2 ^ b.Q * (y - x) :=
    div_le_self (mul_nonneg (by positivity) (sub_nonneg.2 h)) (one_le_pow₀ (by norm_num))
  have m : |sg b.s * (phi b.p y - phi b.p x)| ≤ 2 ^ b.Q * (y - x) := by rw [abs_mul, abs_sg, one_mul]; exact k.trans k'
  have := (abs_le.1 m).1
  linarith only [this]

theorem phiN_at {b : Bn} (hb : b.ok = true) {n : ℕ} (h : 2 ^ b.e ≤ n) :
    |(phiN b.Q (2 ^ (2 * b.Q)) b.p (n * 2 ^ b.Q) : ℝ) - phi b.p n| ≤ 256 := by
  have c := Bn.cst hb
  have h16 : 16 ≤ n := le_trans (by calc 16 = 2 ^ 4 := by norm_num
                                      _ ≤ 2 ^ b.e := Nat.pow_le_pow_right (by norm_num) c.he) h
  have := phiN_ok c.p0 (X := n * 2 ^ b.Q) (Nat.mul_le_mul_right _ h16)
  rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ b.Q ≠ 0)] at this

/-- **No number of the binade is near a zero.** -/
theorem Cov.all {b : Bn} (hb : b.ok = true) {τ Z : ℝ} (hτ : |τ - b.A| ≤ 1) (hZ : |Z - b.o| ≤ 1) (h1 : 1 ≤ b.A) {lo k₀ k₁ : ℕ}
    (h : Cov b τ Z k₀ k₁) (he : edges b lo k₀ k₁ = true) {x : ℝ} {j : ℕ} (hx : lo ≤ x) (hx' : x ≤ 2 ^ (b.e + 1))
    (hj : 2 ^ b.Q * x = j * b.M) (k : ℤ) : (b.H : ℝ) ≤ |2 ^ b.Q * x + sg b.s * phi b.p x - (Z + k * τ)| := by
  simp only [edges, forceN_eq, Bool.and_eq_true, Nat.ble_eq] at he
  obtain ⟨⟨e0, e1⟩, e2⟩ := he
  have e0' : (2 : ℝ) ^ b.e ≤ lo := by exact_mod_cast e0
  obtain ⟨t1, t2⟩ := abs_le.1 hτ
  obtain ⟨z1, z2⟩ := abs_le.1 hZ
  have a1 : (1 : ℝ) ≤ b.A := by exact_mod_cast h1
  have τ0 : 0 ≤ τ := by linarith only [t1, a1]
  rcases lt_or_ge k k₀ with hk | hk
  · -- a zero below
    have p := phiN_at hb e0
    have m := phi_mono hb e0' hx
    generalize phiN b.Q (2 ^ (2 * b.Q)) b.p (lo * 2 ^ b.Q) = f at e1 p
    have e1 : ((b.o + k₀ * b.A + k₀ + 2 + b.H + 256 + bif b.s then 0 else f : ℕ) : ℝ) ≤ (lo * 2 ^ b.Q + b.A + bif b.s then f else 0 : ℕ) :=
      Nat.cast_le.2 e1
    have hk' : (k : ℝ) ≤ k₀ - 1 := by exact_mod_cast (by omega : k ≤ k₀ - 1)
    have m1 := mul_le_mul_of_nonneg_right hk' τ0
    have m2 := mul_le_mul_of_nonneg_left t2 (Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)
    obtain ⟨p1, p2⟩ := abs_le.1 p
    refine le_trans ?_ (le_abs_self _)
    cases hs : b.s <;> rw [hs] at e1 m <;> simp only [Bool.cond_true, Bool.cond_false, sg, ite_true, Bool.false_eq_true, ite_false] at e1 m ⊢ <;>
      push_cast at e1 <;> linarith only [e1, m, m1, m2, p1, p2, t1, z2]
  rcases lt_or_ge k k₁ with hk1 | hk1
  · -- one of the zeros
    lift k to ℕ using (Int.natCast_nonneg k₀).trans hk
    exact_mod_cast h k (by exact_mod_cast hk) (by exact_mod_cast hk1) x j (e0'.trans hx) hj
  · -- a zero above
    have p := phiN_at hb (n := 2 ^ (b.e + 1)) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    have m := phi_mono hb (e0'.trans hx) hx'
    generalize phiN b.Q (2 ^ (2 * b.Q)) b.p (2 ^ (b.e + 1) * 2 ^ b.Q) = f at e2 p
    have e2 : ((2 ^ (b.e + 1) * 2 ^ b.Q + 256 + b.H + k₁ + 1 + bif b.s then f else 0 : ℕ) : ℝ) ≤ (b.o + k₁ * b.A + bif b.s then 0 else f : ℕ) :=
      Nat.cast_le.2 e2
    have hk' : (k₁ : ℝ) ≤ k := by exact_mod_cast hk1
    have m1 := mul_le_mul_of_nonneg_right hk' τ0
    have m2 := mul_le_mul_of_nonneg_left t1 (Nat.cast_nonneg k₁ : (0 : ℝ) ≤ k₁)
    rw [Nat.cast_pow, Nat.cast_ofNat] at p
    obtain ⟨p1, p2⟩ := abs_le.1 p
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    cases hs : b.s <;> rw [hs] at e2 m <;> simp only [Bool.cond_true, Bool.cond_false, sg, ite_true, Bool.false_eq_true, ite_false] at e2 m ⊢ <;>
      push_cast at e2 <;> linarith only [e2, m, m1, m2, p1, p2, z1]

/-! ## The phase of the program -/

/-- `m·p - n·q`. -/
def dL (m n : ℤ) : List ℤ → List ℤ → List ℤ
  | [], q => q.map fun d => -(n * d)
  | c :: p, q => (m * c - n * q.headD 0) :: dL m n p q.tail

theorem ev_dL (m n : ℤ) (t : ℝ) : ∀ p q : List ℤ, ev (dL m n p q) t = m * ev p t - n * ev q t
  | [], [] => by simp [dL, ev]
  | [], d :: q => by
    have := ev_dL m n t [] q
    simp only [dL, ev, List.map_cons] at this ⊢; rw [this]; push_cast; ring
  | c :: p, [] => by simp only [dL, ev, ev_dL m n t p, List.tail_nil, List.headD_nil]; push_cast; ring
  | c :: p, d :: q => by simp only [dL, ev, ev_dL m n t p, List.tail_cons, List.headD_cons]; push_cast; ring

/-- A bound of `|p(y²)|` for `0 ≤ y ≤ 1/lo`. -/
def eU (lo : ℕ) : List ℤ → ℕ
  | [] => 0
  | c :: p => forceN (eU lo p) fun v => c.natAbs + (v / (lo * lo) + 1)

theorem eU_ok {lo : ℕ} (h : 0 < lo) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / (lo * lo)) : ∀ p : List ℤ, |ev p t| ≤ eU lo p
  | [] => by simp [ev, eU]
  | c :: p => by
    have ih := eU_ok h h0 h1 p
    have hl : (0 : ℝ) < lo * lo := by have : (0 : ℝ) < lo := by exact_mod_cast h
                                      positivity
    have g := (div_real (eU lo p) (lo * lo) (Nat.mul_pos h h)).2
    simp only [ev, eU, forceN_eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0]
    have m := mul_le_mul h1 ih (abs_nonneg _) (by positivity)
    have e : |(c : ℝ)| = (c.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast at g ⊢
    rw [e, show (1 : ℝ) / (lo * lo) * eU lo p = eU lo p / (lo * lo) by ring] at *
    linarith only [m, g]

/-- The phase `P/2^D` is that of the blocks but for `H/128`. -/
def samePh (b : Bn) (lo D : ℕ) (P : List ℤ) : Bool :=
  Nat.ble 1 lo && Nat.ble (128 * eU lo (dL (2 ^ D) (2 ^ b.Q) (bif b.s then altZ b.p else (altZ b.p).map (- ·)) P)) (b.H * 2 ^ D * lo)

theorem samePh_spec {b : Bn} {lo D : ℕ} {P : List ℤ} (h : samePh b lo D P = true) {x : ℝ} (hx : lo ≤ x) :
    |sg b.s * phi b.p x - 2 ^ b.Q * ph D P x| ≤ b.H / 128 := by
  simp only [samePh, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h0, h⟩ := h
  have l0 : (0 : ℝ) < lo := by exact_mod_cast h0
  have x0 := l0.trans_le hx
  have y1 : 1 / x ≤ 1 / lo := one_div_le_one_div_of_le l0 hx
  have y0 : 0 ≤ 1 / x := by positivity
  have t1 : (1 / x) ^ 2 ≤ 1 / (lo * lo) := by rw [show 1 / ((lo : ℝ) * lo) = (1 / lo) ^ 2 by ring]; exact pow_le_pow_left₀ y0 y1 2
  have k := eU_ok h0 (by positivity) t1 (dL (2 ^ D) (2 ^ b.Q) (bif b.s then altZ b.p else (altZ b.p).map (- ·)) P)
  rw [ev_dL] at k
  generalize eU lo (dL (2 ^ D) (2 ^ b.Q) (bif b.s then altZ b.p else (altZ b.p).map (- ·)) P) = V at k h
  have h : (128 : ℝ) * V ≤ b.H * 2 ^ D * lo := by exact_mod_cast h
  have e : ev (bif b.s then altZ b.p else (altZ b.p).map (- ·)) ((1 / x) ^ 2) = sg b.s * alt b.p ((1 / x) ^ 2) := by
    cases b.s <;> simp [sg, ev_neg, ev_altZ]
  rw [e] at k
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have r : sg b.s * phi b.p x - 2 ^ b.Q * ph D P x =
      1 / x * (((2 ^ D : ℤ) : ℝ) * (sg b.s * alt b.p ((1 / x) ^ 2)) - ((2 ^ b.Q : ℤ) : ℝ) * ev P ((1 / x) ^ 2)) / 2 ^ D := by
    unfold phi ph odd; push_cast; field_simp
  rw [r, abs_div, abs_mul, abs_of_nonneg y0, abs_of_pos hD, div_le_div_iff₀ hD (by norm_num)]
  have m := mul_le_mul y1 k (abs_nonneg _) (by positivity)
  have m' : (1 : ℝ) / lo * V * 128 ≤ b.H * 2 ^ D := by
    rw [show (1 : ℝ) / lo * V * 128 = 128 * V / lo by ring, div_le_iff₀ l0]; exact h
  linarith only [m, m']

end Mathri.Special.BesselJ.Blocks
