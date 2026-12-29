/-
`compP`: the substitution `comp` of `Mathri.Special.Real.PolyIv`, faster in the kernel for long polynomials. Horner's
scheme runs on the value at `x = 2^K`, one integer instead of a list, with `2^K` above twice each coefficient
(`compL`); the coefficients are then its digits (`undig`), each less `2^(K-1)`. `supP` bounds a polynomial with it on
a number of intervals of the same length, by the sum of the magnitudes of the coefficients.
-/
module

public import Mathri.Special.Real.PolyIv

@[expose] public section

namespace Mathri.Poly

/-- `comp s b a p` at `x = 2^K`. -/
def compE (s K : ℕ) (b a : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: p => forceZ (compE s K b a p) fun q =>
      Int.add (Int.mul c (Int.ofNat (Nat.pow 2 (Nat.mul s p.length)))) (Int.add (Int.mul b q) (Int.mul (Int.mul a q) (Int.ofNat (Nat.pow 2 K))))

/-- A bound of the coefficients of `comp s b a p`. -/
def compL (s c : ℕ) : List ℤ → ℕ
  | [] => 0
  | z :: p => forceN (compL s c p) fun q => Nat.add (Nat.mul z.natAbs (Nat.pow 2 (Nat.mul s p.length))) (Nat.mul c q)

/-- `1 + B + … + B^(n-1)`. -/
def rep (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => forceN (rep B n) fun r => Nat.succ (Nat.mul B r)

/-- The `n` lowest digits of `m` in base `B`, less `H` each. -/
def undig (B H : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, m => Int.subNatNat (Nat.mod m B) H :: forceN (Nat.div m B) (undig B H n)

/-- `comp`. -/
def compP (s : ℕ) (b a : ℤ) (p : List ℤ) : List ℤ :=
  forceN (compL s (Nat.add b.natAbs a.natAbs) p) fun L => forceN (Nat.succ (Nat.log2 L)) fun K =>
    bif Nat.blt L (Nat.pow 2 K) then
      undig (Nat.pow 2 (Nat.succ K)) (Nat.pow 2 K) p.length
        (Int.toNat (Int.add (compE s (Nat.succ K) b a p) (Int.ofNat (Nat.mul (Nat.pow 2 K) (rep (Nat.pow 2 (Nat.succ K)) p.length)))))
    else comp s b a p

private theorem l1_add : ∀ p q : List ℤ, l1 (add p q) ≤ l1 p + l1 q
  | [], q => by simp [add, l1]
  | a :: p, [] => by simp [add, l1]
  | a :: p, b :: q => by
    have h := l1_add p q
    have h2 := Int.natAbs_add_le a b
    simp only [add, l1, Nat.add_eq, Int.add_def] at h ⊢
    change (a + b).natAbs + _ ≤ _
    omega

private theorem l1_smul (c : ℤ) : ∀ p : List ℤ, l1 (smul c p) = c.natAbs * l1 p
  | [] => by simp [smul, l1]
  | a :: p => by
    have h := l1_smul c p
    simp only [smul, List.map_cons, l1, Nat.add_eq] at h ⊢
    rw [h, Int.natAbs_mul, mul_add]

private theorem l1_comp (s : ℕ) (b a : ℤ) : ∀ p : List ℤ, l1 (comp s b a p) ≤ compL s (b.natAbs + a.natAbs) p
  | [] => by simp [comp, l1, compL]
  | c :: p => by
    have h := l1_comp s b a p
    simp only [comp, force_eq, compL, forceN_eq]
    refine (l1_add _ _).trans ?_
    have h1 : l1 (mulLin b a (comp s b a p)) ≤ (b.natAbs + a.natAbs) * l1 (comp s b a p) := by
      refine (l1_add _ _).trans ?_
      have : l1 (0 :: smul a (comp s b a p)) = l1 (smul a (comp s b a p)) := by simp [l1]
      rw [this, l1_smul, l1_smul, add_mul]
    have h2 : l1 [Int.mul c (Int.ofNat (Nat.pow 2 (Nat.mul s p.length)))] = c.natAbs * 2 ^ (s * p.length) := by
      change (c * ((2 ^ (s * p.length) : ℕ) : ℤ)).natAbs + 0 = _
      rw [Int.natAbs_mul, Int.natAbs_natCast, add_zero]
    rw [h2]
    exact Nat.add_le_add_left (h1.trans (Nat.mul_le_mul_left _ h)) _

private theorem length_add : ∀ p q : List ℤ, (add p q).length = max p.length q.length
  | [], q => by simp [add]
  | a :: p, [] => by simp [add]
  | a :: p, b :: q => by simp [add, length_add p q]

private theorem length_comp (s : ℕ) (b a : ℤ) : ∀ p : List ℤ, (comp s b a p).length = p.length
  | [] => rfl
  | c :: p => by
    simp only [comp, force_eq, mulLin, length_add, smul, List.length_map, List.length_cons, List.length_nil, length_comp s b a p]
    omega

private theorem compE_eq (s K : ℕ) (b a : ℤ) : ∀ p : List ℤ, (compE s K b a p : ℝ) = ev (comp s b a p) (2 ^ K)
  | [] => by simp [compE, comp, ev]
  | c :: p => by
    have h := compE_eq s K b a p
    simp only [compE, comp, forceZ_eq, force_eq, mulLin, ev_add, ev_smul, ev]
    rw [← h]
    change ((c * ((2 ^ (s * p.length) : ℕ) : ℤ) + (b * compE s K b a p + a * compE s K b a p * ((2 ^ K : ℕ) : ℤ)) : ℤ) : ℝ) =
      ((c * ((2 ^ (s * p.length) : ℕ) : ℤ) : ℤ) : ℝ) + _ + _
    push_cast; ring

private theorem undig_eq {B H : ℕ} (hB : B = 2 * H) : ∀ (r : List ℤ) (m : ℕ), l1 r < H →
    (m : ℝ) = ev r B + H * rep B r.length → undig B H r.length m = r
  | [], _, _, _ => rfl
  | a :: r, m, h, e => by
    have hl : l1 (a :: r) = a.natAbs + l1 r := rfl
    rw [hl] at h
    have hB0 : 0 < B := by omega
    -- the rest is a natural number
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) = ev r B + H * rep B r.length := by
      have hz : ∀ l : List ℤ, ∃ n : ℤ, (n : ℝ) = ev l B := fun l => by
        induction l with
        | nil => exact ⟨0, by simp [ev]⟩
        | cons x l ih => obtain ⟨n, hn⟩ := ih; exact ⟨x + B * n, by push_cast; rw [hn, ev]⟩
      obtain ⟨n, hn⟩ := hz r
      exact ⟨n + H * rep B r.length, by push_cast; rw [hn]⟩
    have e' : (m : ℤ) = (a + H) + B * n := by
      have hr : (rep B (a :: r).length : ℝ) = B * rep B r.length + 1 := by
        simp only [List.length_cons, rep, forceN_eq]
        change ((B * rep B r.length + 1 : ℕ) : ℝ) = _
        push_cast; ring
      have : ((m : ℤ) : ℝ) = (((a + H) + B * n : ℤ) : ℝ) := by
        push_cast; rw [e, hr, hn, ev]; ring
      exact_mod_cast this
    have a1 : 0 ≤ a + H := by omega
    have a2 : a + H < B := by omega
    have m1 : (m : ℤ) % B = a + H := by rw [e', Int.add_mul_emod_self_left, Int.emod_eq_of_lt a1 a2]
    have m2 : (m : ℤ) / B = n := by
      rw [e', Int.add_mul_ediv_left _ _ (by omega : (B : ℤ) ≠ 0), Int.ediv_eq_zero_of_lt a1 a2, zero_add]
    simp only [List.length_cons, undig, forceN_eq]
    congr 1
    · change Int.subNatNat (m % B) H = a
      rw [Int.subNatNat_eq_coe, Int.natCast_mod, m1]; ring
    · refine undig_eq hB r _ (by omega) ?_
      change ((m / B : ℕ) : ℝ) = _
      rw [← hn, ← m2]; norm_cast

theorem compP_eq (s : ℕ) (b a : ℤ) (p : List ℤ) : compP s b a p = comp s b a p := by
  simp only [compP, forceN_eq]
  cases h : Nat.blt _ _ with
  | false => rfl
  | true =>
    have h1 := (l1_comp s b a p).trans_lt (Nat.le_of_ble_eq_true h)
    set K := Nat.succ (Nat.log2 (compL s (Nat.add b.natAbs a.natAbs) p))
    have hB : Nat.pow 2 (Nat.succ K) = 2 * Nat.pow 2 K := by change 2 ^ (K + 1) = 2 * 2 ^ K; ring
    have hl := length_comp s b a p
    rw [Bool.cond_true]
    conv_lhs => rw [← hl]
    refine undig_eq hB _ _ h1 ?_
    have e1 := compE_eq s (Nat.succ K) b a p
    have eB : ((Nat.pow 2 (Nat.succ K) : ℕ) : ℝ) = 2 ^ Nat.succ K := by
      change ((2 ^ Nat.succ K : ℕ) : ℝ) = _; push_cast; rfl
    rw [eB, ← e1]
    set R := rep (Nat.pow 2 (Nat.succ K)) (comp s b a p).length
    have nn : 0 ≤ compE s (Nat.succ K) b a p + ((Nat.pow 2 K * R : ℕ) : ℤ) := by
      have key : ∀ r : List ℤ, l1 r < Nat.pow 2 K →
          0 ≤ ev r ((Nat.pow 2 (Nat.succ K) : ℕ) : ℝ) + (Nat.pow 2 K : ℕ) * rep (Nat.pow 2 (Nat.succ K)) r.length := by
        intro r
        induction r with
        | nil => intro _; simp [ev, rep]
        | cons x r ih =>
          intro hr
          have hx : x.natAbs + l1 r < Nat.pow 2 K := hr
          have ih := ih (by omega)
          have hx' : 0 ≤ (x : ℝ) + (Nat.pow 2 K : ℕ) := by
            have : 0 ≤ x + (Nat.pow 2 K : ℕ) := by omega
            exact_mod_cast this
          have hr' : (rep (Nat.pow 2 (Nat.succ K)) (x :: r).length : ℝ) =
              (Nat.pow 2 (Nat.succ K) : ℕ) * rep (Nat.pow 2 (Nat.succ K)) r.length + 1 := by
            simp only [List.length_cons, rep, forceN_eq]
            change ((Nat.pow 2 (Nat.succ K) * rep _ r.length + 1 : ℕ) : ℝ) = _
            push_cast; ring
          rw [hr', ev]
          have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.pow 2 (Nat.succ K))) ih
          linarith only [this, hx']
      have := key _ h1
      rw [eB, ← e1] at this
      exact_mod_cast this
    change ((Int.toNat (compE s (Nat.succ K) b a p + ((Nat.pow 2 K * R : ℕ) : ℤ)) : ℕ) : ℝ) = _
    have := congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg nn)
    rw [Int.cast_natCast] at this
    rw [this]; push_cast; rfl

/-- Whether `|p| ≤ E` between `(b - a)/2^s` and `(b + a)/2^s`, by the magnitudes of the coefficients. -/
def supL (s : ℕ) (b a : ℤ) (p : List ℤ) (E : ℕ) : Bool :=
  decide (0 < a) && force (compP s b a p) fun q => Nat.ble (l1 q) (Nat.mul E (Nat.pow 2 (Nat.mul s (Nat.pred p.length))))

theorem supL_spec {s : ℕ} {b a : ℤ} {p : List ℤ} {E : ℕ} (h : supL s b a p E = true) {t : ℝ}
    (h1 : (b - a : ℝ) / 2 ^ s ≤ t) (h2 : t ≤ (b + a : ℝ) / 2 ^ s) : |ev p t| ≤ E := by
  simp only [supL, force_eq, compP_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨ha, h⟩ := h
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  rw [div_le_iff₀ hs] at h1
  rw [le_div_iff₀ hs] at h2
  cases p with
  | nil => simp [ev]
  | cons c p =>
    have hx : |(t * 2 ^ s - b) / a| ≤ 1 := by
      rw [abs_div, abs_of_pos ha', div_le_one ha', abs_le]
      constructor <;> linarith only [h1, h2]
    have k := (ev_le_l1 _ hx).trans ((Nat.cast_le (α := ℝ)).2 h)
    have e := ev_comp s b a ((t * 2 ^ s - b) / a) (c :: p)
    rw [show (b + a * ((t * 2 ^ s - b) / a)) / 2 ^ s = t by field_simp; ring, List.length_cons, mul_add, pow_add,
      mul_one, mul_comm ((2 : ℝ) ^ (s * p.length)), mul_assoc] at e
    have e' := mul_left_cancel₀ hs.ne' e
    rw [e', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (s * p.length))] at k
    have e3 : ((Nat.mul E (Nat.pow 2 (Nat.mul s (Nat.pred (c :: p).length))) : ℕ) : ℝ) = 2 ^ (s * p.length) * E := by
      have : Nat.mul E (Nat.pow 2 (Nat.mul s (Nat.pred (c :: p).length))) = E * 2 ^ (s * p.length) := rfl
      rw [this]; push_cast; ring
    rw [e3] at k
    exact le_of_mul_le_mul_left k (by positivity)

/-- Whether `|p| ≤ E` between `0` and `2n/2^s`. -/
def supP (s n : ℕ) (p : List ℤ) (E : ℕ) : Bool := (List.range n).all fun i => supL s (2 * i + 1 : ℕ) 1 p E

theorem supP_spec {s n : ℕ} {p : List ℤ} {E : ℕ} (h : supP s n p E = true) {w : ℝ} (h0 : 0 < w)
    (h1 : w ≤ (2 * n : ℕ) / 2 ^ s) : |ev p w| ≤ E := by
  unfold supP at h
  rw [List.all_eq_true] at h
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  rw [le_div_iff₀ hs] at h1
  obtain ⟨i, hi⟩ : ∃ i, i = ⌈w * 2 ^ s / 2⌉₊ - 1 := ⟨_, rfl⟩
  have hc0 : 0 < ⌈w * 2 ^ s / 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  have c1 : w * 2 ^ s / 2 ≤ (i : ℝ) + 1 := by
    have := Nat.le_ceil (w * 2 ^ s / 2)
    rw [show ⌈w * 2 ^ s / 2⌉₊ = i + 1 by omega] at this; push_cast at this; exact this
  have c2 : (i : ℝ) < w * 2 ^ s / 2 := Nat.lt_ceil.1 (by omega)
  have hin : i < n := by
    have : ⌈w * 2 ^ s / 2⌉₊ ≤ n := Nat.ceil_le.2 (by push_cast at h1; linarith only [h1])
    omega
  refine supL_spec (h i (List.mem_range.2 hin)) ?_ ?_
  · rw [div_le_iff₀ hs]; push_cast; linarith only [c2]
  · rw [le_div_iff₀ hs]; push_cast; linarith only [c1]

end Mathri.Poly
