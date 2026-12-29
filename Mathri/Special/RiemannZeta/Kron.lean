/-
The product of two integer polynomials by one product of integers (`mulK`), which the kernel does at once: the
coefficients are the digits in base `2^B`, of either sign, of the product of the values at `2^B`. `mulK` checks that
the digits are small, and then they are the coefficients (`ev_mulK`), and `imulK` is `imul` with it.
-/
module

public import Mathri.Special.RiemannZeta.Fix

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.Poly

/-- The value at `2^B`. -/
def pack (B : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: p => forceZ (pack B p) fun r => a + r * 2 ^ B

/-- `n` digits in base `2^B`, from `-2^(B-1)` to `2^(B-1)`. -/
def unpack (B : ℕ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n + 1, z => forceZ ((z + 2 ^ (B - 1)) / 2 ^ B) fun q => forceZ (z - q * 2 ^ B) fun r => r :: unpack B n q

/-- Whether every coefficient is below `m` in magnitude. -/
def allLt (m : ℕ) : List ℤ → Bool
  | [] => true
  | a :: p => Nat.blt a.natAbs m && allLt m p

/-- `p·q`. -/
def mulK (p q : List ℤ) : List ℤ :=
  forceN (l1 p * l1 q) fun m => forceN (Nat.log2 m + 3) fun B =>
    force (unpack B (p.length + q.length) (pack B p * pack B q)) fun r =>
      if m < 2 ^ (B - 1) ∧ allLt (2 ^ (B - 1)) r = true ∧ pack B r = pack B p * pack B q then r else mul p q

theorem pack_cons (B : ℕ) (a : ℤ) (p : List ℤ) : pack B (a :: p) = a + pack B p * 2 ^ B := by
  rw [pack, forceZ_eq]

private theorem pack_mul (B : ℕ) (p : List ℤ) : ((pack B p : ℤ) : ℝ) = ev p (2 ^ B) := by
  induction p with
  | nil => simp [pack, ev]
  | cons a p ih => rw [pack_cons, ev]; push_cast; rw [ih]; ring

/-- Small digits are determined by the value. -/
private theorem digits {m B : ℕ} (hB : 2 * m ≤ 2 ^ B) : ∀ p q : List ℤ, (∀ a ∈ p, a.natAbs < m) → (∀ a ∈ q, a.natAbs < m) →
    pack B p = pack B q → ∀ x, ev p x = ev q x := by
  have key : ∀ a b r s : ℤ, a.natAbs < m → b.natAbs < m → a + r * 2 ^ B = b + s * 2 ^ B → a = b ∧ r = s := by
    intro a b r s ha hb h
    have hP : (0 : ℤ) < 2 ^ B := by positivity
    have hB' : 2 * (m : ℤ) ≤ 2 ^ B := by exact_mod_cast hB
    have e : a - b = (s - r) * 2 ^ B := by linarith only [h]
    have h0 : s - r = 0 := by
      by_contra h0
      have h1 : 1 ≤ |s - r| := Int.one_le_abs h0
      have h2 : |a - b| = |s - r| * 2 ^ B := by rw [e, abs_mul, abs_of_pos hP]
      have h3 := mul_le_mul_of_nonneg_right h1 hP.le
      have h4 := abs_sub a b
      rw [Int.abs_eq_natAbs a, Int.abs_eq_natAbs b] at h4
      omega
    rw [h0, zero_mul] at e
    exact ⟨by linarith only [e], by linarith only [h0]⟩
  have m0 : ∀ {a : ℤ}, a.natAbs < m → (0 : ℤ).natAbs < m := fun h => lt_of_le_of_lt (Nat.zero_le _) h
  intro p
  induction p with
  | nil =>
    intro q
    induction q with
    | nil => intros; rfl
    | cons b q ih =>
      intro hp hq h x
      rw [pack_cons] at h
      have hb := hq b List.mem_cons_self
      obtain ⟨h1, h2⟩ := key 0 b 0 (pack B q) (m0 hb) hb (by simpa [pack] using h)
      have e := ih (by simp) (fun a ha => hq a (List.mem_cons_of_mem _ ha)) (by rw [← h2]; rfl) x
      simp only [ev] at e ⊢
      rw [← e, ← h1]; simp
  | cons a p ih =>
    intro q hp hq h x
    have ha := hp a List.mem_cons_self
    have hp' := fun c hc => hp c (List.mem_cons_of_mem _ hc)
    cases q with
    | nil =>
      rw [pack_cons] at h
      obtain ⟨h1, h2⟩ := key a 0 (pack B p) 0 ha (m0 ha) (by simpa [pack] using h)
      have e := ih [] hp' (by simp) (by rw [h2]; rfl) x
      simp only [ev] at e ⊢
      rw [e, h1]; simp
    | cons b q =>
      rw [pack_cons, pack_cons] at h
      obtain ⟨h1, h2⟩ := key a b _ _ ha (hq b List.mem_cons_self) h
      rw [ev, ev, ih q hp' (fun c hc => hq c (List.mem_cons_of_mem _ hc)) h2 x, h1]

private theorem natAbs_le_l1 : ∀ (p : List ℤ), ∀ a ∈ p, a.natAbs ≤ l1 p
  | b :: p, a, h => by
    rw [l1, Nat.add_eq]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := natAbs_le_l1 p a h; omega

private theorem l1_add : ∀ p q : List ℤ, l1 (add p q) ≤ l1 p + l1 q
  | [], q => by simp [add, l1]
  | a :: p, [] => by simp [add, l1]
  | a :: p, b :: q => by
    have h := l1_add p q
    have h2 := Int.natAbs_add_le a b
    simp only [add, l1, Nat.add_eq, Int.add_def]; omega

private theorem l1_smul (c : ℤ) : ∀ p : List ℤ, l1 (smul c p) = c.natAbs * l1 p
  | [] => by simp [smul, l1]
  | a :: p => by
    have h := l1_smul c p
    simp only [smul, List.map_cons, l1, Nat.add_eq] at h ⊢
    rw [h, Int.natAbs_mul, Nat.mul_add]

private theorem l1_mul : ∀ p q : List ℤ, l1 (mul p q) ≤ l1 p * l1 q
  | [], q => by simp [mul, l1]
  | a :: p, q => by
    have h := l1_mul p q
    have h2 := l1_add (smul a q) (0 :: mul p q)
    rw [l1_smul] at h2
    simp only [l1, Nat.add_eq, Int.natAbs_zero, Nat.zero_add] at h2
    simp only [mul, force_eq, l1, Nat.add_eq, Nat.add_mul]; omega

private theorem allLt_spec {m : ℕ} : ∀ {p : List ℤ}, allLt m p = true → ∀ a ∈ p, a.natAbs < m
  | b :: p, h, a, ha => by
    simp only [allLt, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Nat.le_of_ble_eq_true h.1
    · exact allLt_spec h.2 a ha

theorem ev_mulK (p q : List ℤ) (x : ℝ) : ev (mulK p q) x = ev p x * ev q x := by
  simp only [mulK, forceN_eq, force_eq]
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    rw [← ev_mul]
    have hB : 2 * 2 ^ (Nat.log2 (l1 p * l1 q) + 3 - 1) ≤ 2 ^ (Nat.log2 (l1 p * l1 q) + 3) := by
      rw [show Nat.log2 (l1 p * l1 q) + 3 - 1 = Nat.log2 (l1 p * l1 q) + 2 by omega, ← pow_succ']
    refine digits hB _ _ (allLt_spec h2) (fun a ha => ?_) ?_ x
    · exact lt_of_le_of_lt ((natAbs_le_l1 _ a ha).trans (l1_mul p q)) h1
    · rw [h3]
      have : ((pack (Nat.log2 (l1 p * l1 q) + 3) (mul p q) : ℤ) : ℝ) = ((pack (Nat.log2 (l1 p * l1 q) + 3) p *
        pack (Nat.log2 (l1 p * l1 q) + 3) q : ℤ) : ℝ) := by
        push_cast; rw [pack_mul, pack_mul, pack_mul, ev_mul]
      exact_mod_cast this.symm
  · exact ev_mul p q x

variable {K : ℕ} {f g : ℝ → ℝ} {A B : IMod}

/-- `imul`. -/
def imulK (K : ℕ) (A B : IMod) : IMod :=
  force (mulK A.p B.p) fun p => ⟨idiv (2 ^ K) p, (A.e * (l1 B.p + B.e) + l1 A.p * B.e) / 2 ^ K + 1 + p.length⟩

theorem imulK_ok (hA : IOk K f A) (hB : IOk K g B) : IOk K (fun x => f x * g x) (imulK K A B) := by
  intro x hx
  have ha := hA x hx
  have hb := hB x hx
  have pa := ev_le_l1 A.p hx
  have pb := ev_le_l1 B.p hx
  have h2 := idiv_err (d := 2 ^ K) (by positivity) (mulK A.p B.p) hx
  rw [ev_mulK] at h2
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have h3 := nat_div_le (A.e * (l1 B.p + B.e) + l1 A.p * B.e) (2 ^ K) (by positivity)
  simp only [imulK, force_eq]
  set a := 2 ^ K * f x
  set b := 2 ^ K * g x
  have hbb : |b| ≤ l1 B.p + B.e := by
    have := abs_sub_abs_le_abs_sub b (ev B.p x); linarith only [this, hb, pb]
  have h4 : |a * b - ev A.p x * ev B.p x| ≤ A.e * (l1 B.p + B.e) + l1 A.p * B.e := by
    have e : a * b - ev A.p x * ev B.p x = (a - ev A.p x) * b + ev A.p x * (b - ev B.p x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul ha hbb (abs_nonneg _) (Nat.cast_nonneg _)
    · rw [abs_mul]; exact mul_le_mul pa hb (abs_nonneg _) (Nat.cast_nonneg _)
  have h5 : |a * b / 2 ^ K - ev A.p x * ev B.p x / 2 ^ K| ≤
      ((A.e * (l1 B.p + B.e) + l1 A.p * B.e : ℕ) : ℝ) / 2 ^ K := by
    rw [← sub_div, abs_div, abs_of_pos hK]
    push_cast
    exact div_le_div_of_nonneg_right h4 hK.le
  have e : 2 ^ K * (f x * g x) = a * b / 2 ^ K := by
    simp only [a, b]; field_simp
  rw [e]
  push_cast at h2 h3 h5 ⊢
  have := abs_sub_le (a * b / 2 ^ K) (ev A.p x * ev B.p x / 2 ^ K) (ev (idiv (2 ^ K) (mulK A.p B.p)) x)
  linarith only [this, h2, h3, h5]

/-- `supLe` for a polynomial whose coefficients from the `d`th on are small: those by their magnitudes. The change to the
Chebyshev basis takes a time quadratic in `d`. -/
def supT (d : ℕ) (p : List ℤ) (E : ℕ) : Bool :=
  forceN (l1 (p.drop d)) fun t => Nat.ble t E && supLe (p.take d) (E - t)

theorem supT_spec {d : ℕ} {p : List ℤ} {E : ℕ} (h : supT d p E = true) {x : ℝ} (hx : |x| ≤ 1) : |ev p x| ≤ E := by
  simp only [supT, forceN_eq, Bool.and_eq_true] at h
  have h1 : l1 (p.drop d) ≤ E := Nat.le_of_ble_eq_true h.1
  have h2 := supLe_spec h.2 hx
  rw [Nat.cast_sub h1] at h2
  have k := itake_ok (K := 0) (f := ev p) (A := ⟨p, 0⟩) d (fun x _ => by simp) x hx
  simp only [itake, pow_zero, one_mul, Nat.zero_add] at k
  have := abs_add_le (ev p x - ev (p.take d) x) (ev (p.take d) x)
  rw [sub_add_cancel] at this
  linarith only [this, k, h2]

end Mathri.Special.RiemannZeta
