/-
The fraction cut after 14 terms: `|I_x(a, b) - D·p_14/q_14| ≤ ε·I_x(a, b)` for all positive `a`, `b` and `x` up to a little
beyond

* `(a+1)/(a+b+2)` for `a, b ≥ 1`: `ε = 2^-32` for `a < 8` (`acc_B1`); for `b < 8 ≤ a` `2^-26`, and `2^-30` if `b ≥ 2` (`acc_B2`);
* `(a+b-1)/(a+b+2)` for `b ≤ 1 ≤ a`: `ε = 2^-26` (`acc_C`);
* `a/(a+2b)` for `a, b ≥ 8`: `ε = 2^-30` (`acc_A`);
* `1/2` for `a, b < 2`: `ε = 2^-32` (`acc_D`), and for `2 ≤ a < 4`, `b < 1` (`acc_E`);
* `3/(a+b+2)` for `a < 1`, `a + b ≥ 2`: `ε = 2^-32` (`acc_S`).

A bounded parameter is `(l + h·u)/(1 + u)`, an unbounded one `l + u`, `u ≥ 0`: every bound is that some polynomials in `u` and `v`
have no negative coefficient, which the kernel sees in their packed values (`Mathri.Special.BetaincReg.Pack`).
-/
module

public import Mathri.Special.BetaincReg.CheckOK
public import Mathri.Special.BetaincReg.Wt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BetaincReg

open FloatLib.Numerics

/-- Polynomials in `u` and `v`. -/
inductive PE where
  | c (z : ℤ)
  | u
  | v
  | add (p q : PE)
  | mul (p q : PE)

namespace PE

noncomputable def r : PE → ℝ → ℝ → ℝ
  | c z, _, _ => z
  | u, x, _ => x
  | v, _, y => y
  | add p q, x, y => p.r x y + q.r x y
  | mul p q, x, y => p.r x y * q.r x y

def p (B D : ℕ) : PE → Pk
  | c z => cP z
  | u => uP B
  | v => vP B D
  | add a b => addP (a.p B D) (b.p B D)
  | mul a b => mulP (a.p B D) (b.p B D)

theorem ok (B D E : ℕ) : ∀ e : PE, IsP B D E (fun x y _ => e.r x y) (e.p B D)
  | c z => cP_ok z
  | u => uP_ok
  | v => vP_ok
  | add a b => addP_ok (ok B D E a) (ok B D E b)
  | mul a b => mulP_ok (ok B D E a) (ok B D E b)

/-- `(l + h·x)/(1 + x)` and `l + x`. -/
def lin (l h : ℤ) (x : PE) : PE := add (c l) (mul (c h) x)

end PE

/-- `a = A/K`, `b = B/K`, `x0 = X/Z`. -/
structure BE where
  A : PE
  B : PE
  K : PE
  X : PE
  Z : PE

def BE.box (q : BE) (B D : ℕ) : Box := ⟨q.A.p B D, q.B.p B D, q.K.p B D, q.X.p B D, q.Z.p B D⟩

theorem BE.isBox (q : BE) (B D E : ℕ) : IsBox B D E q.A.r q.B.r q.K.r q.X.r q.Z.r (q.box B D) :=
  ⟨q.A.ok B D E, q.B.ok B D E, q.K.ok B D E, q.X.ok B D E, q.Z.ok B D E⟩

/-- Both checks. -/
def BE.chk (q : BE) (e m : ℕ) (wa : Bool) : Bool :=
  monoOK 420 32 32 (q.box 420 32) 14 m && cmpOK 1000 80 80 (q.box 1000 80) 14 e wa

theorem BE.tail {q : BE} {e m : ℕ} {wa : Bool} (h : q.chk e m wa = true) {u v α β x0 : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hα : 0 < α) (hK : 0 < q.K.r u v) (hZ : 0 < q.Z.r u v) (h0 : 0 < x0) (eA : q.A.r u v = α * q.K.r u v)
    (eB : q.B.r u v = β * q.K.r u v) (eX : q.X.r u v = x0 * q.Z.r u v) {t : ℝ} (ht : 0 < t) (htx : t ≤ x0) :
    0 < qn α β t 14 ∧ |cn α β t 14| ≤ (bif wa then 1 / α else 1) / 2 ^ e * (t / x0) ^ (2 * m) * qn α β t 14 ^ 2 := by
  unfold BE.chk at h
  rw [Bool.and_eq_true] at h
  exact box_tail (q.isBox 420 32 32) (q.isBox 1000 80 80) (by norm_num) (by norm_num) (by norm_num) h.1 h.2 hu hv hα hK hZ h0 eA eB eX ht htx

open PE

/-- `1 + x`. -/
def o1 (x : PE) : PE := lin 1 1 x

/-- `(a+1)/(a+b+2)`, enlarged by `1/1024`. -/
def bB (A B K : PE) : BE := ⟨A, B, K, mul (c 1025) (add A K), mul (c 1024) (add (add A B) (mul (c 2) K))⟩
/-- `(a+1)/(a+b+2)`, `1 - x0` reduced by `1/1024`. -/
def bB' (A B K : PE) : BE := ⟨A, B, K, add (mul (c 1024) A) (add B (mul (c 1025) K)), mul (c 1024) (add (add A B) (mul (c 2) K))⟩
/-- `(a+b-1)/(a+b+2)`, `1 - x0` reduced by `1/1024`. -/
def bC (A B K : PE) : BE :=
  ⟨A, B, K, add (mul (c 1024) (add A B)) (mul (c (-1021)) K), mul (c 1024) (add (add A B) (mul (c 2) K))⟩
/-- `x0/(1-x0) = a/(2b)`, enlarged by `1/1024`. -/
def bA (A B K : PE) : BE := ⟨A, B, K, mul (c 1025) A, add (mul (c 1025) A) (mul (c 2048) B)⟩
/-- `1/2`, enlarged by `1/1024`. -/
def bD (A B K : PE) : BE := ⟨A, B, K, c 1025, c 2048⟩
/-- `3/(a+b+2)`, enlarged by `1/1024`. -/
def bS (A B K : PE) : BE := ⟨A, B, K, mul (c 3075) K, mul (c 1024) (add (add A B) (mul (c 2) K))⟩

/-- `a` in `[l, h)`, `b ≥ m`; `a ≥ l`, `b` in `[m, k)`; both bounded; both not. -/
def bu (f : PE → PE → PE → BE) (l h m : ℤ) : BE := f (lin l h u) (mul (lin m 1 v) (o1 u)) (o1 u)
def ub (f : PE → PE → PE → BE) (l m k : ℤ) : BE := f (mul (lin l 1 u) (o1 v)) (lin m k v) (o1 v)
def bb (f : PE → PE → PE → BE) (l h m k : ℤ) : BE := f (mul (lin l h u) (o1 v)) (mul (lin m k v) (o1 u)) (mul (o1 u) (o1 v))
def uu (f : PE → PE → PE → BE) (l m : ℤ) : BE := f (lin l 1 u) (lin m 1 v) (c 1)

private theorem kB1 : (bu bB 1 2 1).chk 32 0 false = true := by decide +kernel
private theorem kB2 : (bu bB 2 4 1).chk 32 0 false = true := by decide +kernel
private theorem kB3 : (bu bB 4 8 1).chk 32 0 false = true := by decide +kernel
private theorem kB4 : (ub bB' 8 1 2).chk 26 0 false = true := by decide +kernel
private theorem kB5 : (ub bB' 8 2 4).chk 30 0 false = true := by decide +kernel
private theorem kB6 : (ub bB' 8 4 8).chk 30 0 false = true := by decide +kernel
private theorem kC1 : (bb bC 1 4 0 1).chk 26 0 false = true := by decide +kernel
private theorem kC2 : (ub bC 4 0 1).chk 26 0 false = true := by decide +kernel
private theorem kA : (uu bA 8 8).chk 30 0 false = true := by decide +kernel
private theorem kD : (bb bD 0 2 0 2).chk 32 3 true = true := by decide +kernel
private theorem kE : (bb bD 2 4 0 1).chk 32 0 false = true := by decide +kernel
/-- `a = u/(1+u)`, `b = 2 - a + v`. -/
def eS : BE := bS u (add (lin 2 1 u) (mul v (o1 u))) (o1 u)
private theorem kS : eS.chk 32 6 true = true := by decide +kernel

/-! The accuracies. -/

/-- The approximation. -/
noncomputable def ap (a b x : ℝ) : ℝ := dn a b x * (pn a b x 14 / qn a b x 14)

private theorem acc0 {a b x0 x : ℝ} {e : ℕ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (hx : x ≤ x0)
    (h : ∀ t, 0 < t → t ≤ x0 → 0 < qn a b t 14 ∧
      |cn a b t 14| ≤ (bif false then 1 / a else 1) / 2 ^ e * (t / x0) ^ (2 * 0) * qn a b t 14 ^ 2) :
    |betainc a b x - ap a b x| ≤ 1 / 2 ^ e * betainc a b x := by
  refine frac_near ha hb h0 h1 14 (fun t ht => ?_) fun t ht => ?_
  · rcases ht.1.eq_or_lt with e | e
    · rw [← e]; exact (qn_at0 ha b 14).ne'
    · exact (h t e (ht.2.trans hx)).1.ne'
  · simpa using (h t ht.1 (ht.2.le.trans hx)).2

private theorem accw {a b x0 x : ℝ} {e m : ℕ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (hx : x ≤ x0)
    (hw : 1 ≤ a - (a + b) * x + 2 * m * (1 - x)) (h : ∀ t, 0 < t → t ≤ x0 → 0 < qn a b t 14 ∧
      |cn a b t 14| ≤ (bif true then 1 / a else 1) / 2 ^ e * (t / x0) ^ (2 * m) * qn a b t 14 ^ 2) :
    |betainc a b x - ap a b x| ≤ 1 / 2 ^ e * betainc a b x := by
  have k := frac_wt_rel ha hb h0 h1 14 m zero_le_one (by positivity : 0 ≤ 1 / a / 2 ^ e) (by rw [one_mul]; exact hw) fun t t0 tx => by
    obtain ⟨q1, q2⟩ := h t t0 (tx.trans hx)
    refine ⟨q1, q2.trans ?_⟩
    have : t / x0 ≤ t / x := div_le_div_of_nonneg_left t0.le h0 hx
    have : 0 ≤ t / x0 := div_nonneg t0.le (h0.le.trans hx)
    simp only [Bool.cond_true]
    gcongr
  have e : a * (1 * (1 / a / 2 ^ e)) = 1 / 2 ^ e := by field_simp
  rwa [e] at k

/-- `(a - l)/(h - a)`. -/
private theorem par {a l h : ℝ} (h1 : l ≤ a) (h2 : a < h) : ∃ u, 0 ≤ u ∧ l + h * u = a * (1 + u) :=
  ⟨(a - l) / (h - a), div_nonneg (by linarith only [h1]) (by linarith only [h2]), by
    have : h - a ≠ 0 := by intro h; linarith only [h, h2]
    field_simp; ring⟩

section
variable {a b x : ℝ}

/-- The boxes with the first parameter bounded, both bounded, the second bounded, for `x0 = X/Z`. -/
private theorem go {q : BE} {e m : ℕ} {wa : Bool} (hq : q.chk e m wa = true) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a)
    (hK : 0 < q.K.r u v) (hZ : 0 < q.Z.r u v) (hX : 0 < q.X.r u v) (eA : q.A.r u v = a * q.K.r u v)
    (eB : q.B.r u v = b * q.K.r u v) {x0 : ℝ} (e0 : x0 = q.X.r u v / q.Z.r u v) : ∀ t, 0 < t → t ≤ x0 → 0 < qn a b t 14 ∧
      |cn a b t 14| ≤ (bif wa then 1 / a else 1) / 2 ^ e * (t / x0) ^ (2 * m) * qn a b t 14 ^ 2 := by
  subst e0
  exact fun t t0 tx => BE.tail hq hu hv ha hK hZ (div_pos hX hZ) eA eB (div_mul_cancel₀ _ hZ.ne').symm t0 tx

theorem acc_B1 (ha : 1 ≤ a) (ha8 : a < 8) (hb : 1 ≤ b) (h0 : 0 < x) (h1 : x < 1) (hx : x * (a + b + 2) ≤ 1025 / 1024 * (a + 1)) :
    |betainc a b x - ap a b x| ≤ 1 / 2 ^ 32 * betainc a b x := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have hr : 0 < a + b + 2 := by linarith only [ha, hb]
  have hx' : x ≤ 1025 * (a + 1) / (1024 * (a + b + 2)) := by rw [le_div_iff₀ (by positivity)]; linarith only [hx]
  have key : ∀ {l h : ℤ}, (bu bB l h 1).chk 32 0 false = true → (l : ℝ) ≤ a → a < h → |betainc a b x - ap a b x| ≤ 1 / 2 ^ 32 * betainc a b x := by
    intro l h hq hl hh
    obtain ⟨u, hu, eu⟩ := par hl hh
    have hv : 0 ≤ b - 1 := by linarith only [hb]
    have eA : (bu bB l h 1).A.r u (b - 1) = a * (1 + u) := by simp [bu, bB, lin, PE.r, eu]
    have eB : (bu bB l h 1).B.r u (b - 1) = b * (1 + u) := by simp [bu, bB, lin, o1, PE.r]
    have eK : (bu bB l h 1).K.r u (b - 1) = 1 + u := by simp [bu, bB, lin, o1, PE.r]
    have eX : (bu bB l h 1).X.r u (b - 1) = 1025 * (a + 1) * (1 + u) := by
      simp only [bu, bB, lin, o1, PE.r]; push_cast; rw [eu]; ring
    have eZ : (bu bB l h 1).Z.r u (b - 1) = 1024 * (a + b + 2) * (1 + u) := by
      simp only [bu, bB, lin, o1, PE.r]; push_cast; rw [eu]; ring
    exact acc0 a0 b0 h0 h1 hx' (go hq hu hv a0 (by rw [eK]; positivity) (by rw [eZ]; positivity) (by rw [eX]; positivity)
      (by rw [eA, eK]) (by rw [eB, eK]) (by rw [eX, eZ, mul_div_mul_right _ _ (by positivity)]))
  rcases lt_or_ge a 2 with h | h
  · exact key kB1 (by push_cast; exact ha) (by push_cast; exact h)
  · rcases lt_or_ge a 4 with h' | h'
    · exact key kB2 (by push_cast; exact h) (by push_cast; exact h')
    · exact key kB3 (by push_cast; exact h') (by push_cast; exact ha8)

theorem acc_B2 (ha : 8 ≤ a) (hb : 1 ≤ b) (hb8 : b < 8) (h0 : 0 < x) (h1 : x < 1)
    (hx : 1023 / 1024 * (b + 1) ≤ (1 - x) * (a + b + 2)) : 
    |betainc a b x - ap a b x| ≤ 1 / 2 ^ 26 * betainc a b x ∧ (2 ≤ b → |betainc a b x - ap a b x| ≤ 1 / 2 ^ 30 * betainc a b x) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have hx' : x ≤ (1024 * a + b + 1025) / (1024 * (a + b + 2)) := by rw [le_div_iff₀ (by positivity)]; linarith only [hx]
  have key : ∀ {l h : ℤ} {e : ℕ}, (ub bB' 8 l h).chk e 0 false = true → (l : ℝ) ≤ b → b < h →
      |betainc a b x - ap a b x| ≤ 1 / 2 ^ e * betainc a b x := by
    intro l h e hq hl hh
    obtain ⟨v, hv, ev⟩ := par hl hh
    have hu : 0 ≤ a - 8 := by linarith only [ha]
    have eA : (ub bB' 8 l h).A.r (a - 8) v = a * (1 + v) := by simp [ub, bB', lin, o1, PE.r]
    have eB : (ub bB' 8 l h).B.r (a - 8) v = b * (1 + v) := by simp [ub, bB', lin, PE.r, ev]
    have eK : (ub bB' 8 l h).K.r (a - 8) v = 1 + v := by simp [ub, bB', lin, o1, PE.r]
    have eX : (ub bB' 8 l h).X.r (a - 8) v = (1024 * a + b + 1025) * (1 + v) := by
      simp only [ub, bB', lin, o1, PE.r]; push_cast; rw [ev]; ring
    have eZ : (ub bB' 8 l h).Z.r (a - 8) v = 1024 * (a + b + 2) * (1 + v) := by
      simp only [ub, bB', lin, o1, PE.r]; push_cast; rw [ev]; ring
    exact acc0 a0 b0 h0 h1 hx' (go hq hu hv a0 (by rw [eK]; positivity) (by rw [eZ]; positivity) (by rw [eX]; positivity)
      (by rw [eA, eK]) (by rw [eB, eK]) (by rw [eX, eZ, mul_div_mul_right _ _ (by positivity)]))
  rcases lt_or_ge b 2 with h | h
  · exact ⟨key kB4 (by push_cast; exact hb) (by push_cast; exact h), fun h' => absurd h' (not_le.2 h)⟩
  · have k : |betainc a b x - ap a b x| ≤ 1 / 2 ^ 30 * betainc a b x := by
      rcases lt_or_ge b 4 with h' | h'
      · exact key kB5 (by push_cast; exact h) (by push_cast; exact h')
      · exact key kB6 (by push_cast; exact h') (by push_cast; exact hb8)
    exact ⟨k.trans (mul_le_mul_of_nonneg_right (by norm_num) (betainc_pos a0 b0 h0 h1.le).le), fun _ => k⟩

theorem acc_A (ha : 8 ≤ a) (hb : 8 ≤ b) (h0 : 0 < x) (h1 : x < 1) (hx : 2 * b * x ≤ 1025 / 1024 * a * (1 - x)) :
    |betainc a b x - ap a b x| ≤ 1 / 2 ^ 30 * betainc a b x := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have hx' : x ≤ 1025 * a / (1025 * a + 2048 * b) := by rw [le_div_iff₀ (by positivity)]; linarith only [hx]
  have hu : 0 ≤ a - 8 := by linarith only [ha]
  have hv : 0 ≤ b - 8 := by linarith only [hb]
  have eA : (uu bA 8 8).A.r (a - 8) (b - 8) = a := by simp [uu, bA, lin, PE.r]
  have eB : (uu bA 8 8).B.r (a - 8) (b - 8) = b := by simp [uu, bA, lin, PE.r]
  have eK : (uu bA 8 8).K.r (a - 8) (b - 8) = 1 := by simp [uu, bA, PE.r]
  have eX : (uu bA 8 8).X.r (a - 8) (b - 8) = 1025 * a := by simp [uu, bA, lin, PE.r]
  have eZ : (uu bA 8 8).Z.r (a - 8) (b - 8) = 1025 * a + 2048 * b := by simp [uu, bA, lin, PE.r]
  exact acc0 a0 b0 h0 h1 hx' (go kA hu hv a0 (by rw [eK]; positivity) (by rw [eZ]; positivity)
    (by rw [eX]; positivity) (by rw [eA, eK, mul_one]) (by rw [eB, eK, mul_one]) (by rw [eX, eZ]))

theorem acc_D (ha : 0 < a) (ha2 : a < 2) (hb : 0 < b) (hb2 : b < 2) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) :
    |betainc a b x - ap a b x| ≤ 1 / 2 ^ 32 * betainc a b x := by
  obtain ⟨u, hu, eu⟩ := par ha.le ha2
  obtain ⟨v, hv, ev⟩ := par hb.le hb2
  rw [zero_add] at eu ev
  have eA : (bb bD 0 2 0 2).A.r u v = a * ((1 + u) * (1 + v)) := by simp [bb, bD, lin, o1, PE.r, eu]; ring
  have eB : (bb bD 0 2 0 2).B.r u v = b * ((1 + u) * (1 + v)) := by simp [bb, bD, lin, o1, PE.r, ev]; ring
  have eK : (bb bD 0 2 0 2).K.r u v = (1 + u) * (1 + v) := by simp [bb, bD, lin, o1, PE.r]
  have eX : (bb bD 0 2 0 2).X.r u v = 1025 := by simp [bb, bD, PE.r]
  have eZ : (bb bD 0 2 0 2).Z.r u v = 2048 := by simp [bb, bD, PE.r]
  refine accw ha hb h0 (by linarith only [hx]) hx ?_ (go kD hu hv ha (by rw [eK]; positivity) (by rw [eZ]; positivity)
    (by rw [eX]; positivity) (by rw [eA, eK]) (by rw [eB, eK]) (by rw [eX, eZ]))
  have h2 := mul_le_mul_of_nonneg_left hx (by linarith only [ha, hb] : 0 ≤ a + b)
  push_cast; linarith only [h2, hx, ha, hb2]

/-- `2 ≤ a < 4`, `b < 1`. -/
theorem acc_E (ha2 : 2 ≤ a) (ha4 : a < 4) (hb : 0 < b) (hb1 : b < 1) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) :
    |betainc a b x - ap a b x| ≤ 1 / 2 ^ 32 * betainc a b x := by
  have ha : 0 < a := by linarith only [ha2]
  obtain ⟨u, hu, eu⟩ := par ha2 ha4
  obtain ⟨v, hv, ev⟩ := par hb.le hb1
  rw [zero_add, one_mul] at ev
  have eA : (bb bD 2 4 0 1).A.r u v = a * ((1 + u) * (1 + v)) := by
    simp only [bb, bD, lin, o1, PE.r]; push_cast; linear_combination (1 + v) * eu
  have eB : (bb bD 2 4 0 1).B.r u v = b * ((1 + u) * (1 + v)) := by
    simp only [bb, bD, lin, o1, PE.r]; push_cast; linear_combination (1 + u) * ev
  have eK : (bb bD 2 4 0 1).K.r u v = (1 + u) * (1 + v) := by simp [bb, bD, lin, o1, PE.r]
  have eX : (bb bD 2 4 0 1).X.r u v = 1025 := by simp [bb, bD, PE.r]
  have eZ : (bb bD 2 4 0 1).Z.r u v = 2048 := by simp [bb, bD, PE.r]
  exact acc0 ha hb h0 (by linarith only [hx]) hx (go kE hu hv ha (by rw [eK]; positivity) (by rw [eZ]; positivity)
    (by rw [eX]; positivity) (by rw [eA, eK]) (by rw [eB, eK]) (by rw [eX, eZ]))

theorem acc_C (ha : 1 ≤ a) (hb : 0 < b) (hb1 : b < 1) (h0 : 0 < x) (h1 : x < 1) (hx : 3 * (1023 / 1024) ≤ (1 - x) * (a + b + 2)) :
    |betainc a b x - ap a b x| ≤ 1 / 2 ^ 26 * betainc a b x := by
  have a0 : 0 < a := by linarith only [ha]
  have hx' : x ≤ (1024 * (a + b) - 1021) / (1024 * (a + b + 2)) := by rw [le_div_iff₀ (by positivity)]; linarith only [hx]
  have pX : 0 < 1024 * (a + b) - 1021 := by linarith only [ha, hb]
  obtain ⟨v, hv, ev⟩ := par hb.le hb1
  rw [zero_add, one_mul] at ev
  rcases lt_or_ge a 4 with h | h
  · obtain ⟨u, hu, eu⟩ := par ha h
    have eA : (bb bC 1 4 0 1).A.r u v = a * ((1 + u) * (1 + v)) := by
      simp only [bb, bC, lin, o1, PE.r]; push_cast; rw [eu]; ring
    have eB : (bb bC 1 4 0 1).B.r u v = b * ((1 + u) * (1 + v)) := by
      simp only [bb, bC, lin, o1, PE.r]; push_cast; linear_combination (1 + u) * ev
    have eK : (bb bC 1 4 0 1).K.r u v = (1 + u) * (1 + v) := by simp [bb, bC, lin, o1, PE.r]
    have eX : (bb bC 1 4 0 1).X.r u v = (1024 * (a + b) - 1021) * ((1 + u) * (1 + v)) := by
      simp only [bb, bC, lin, o1, PE.r]; push_cast; rw [eu]; linear_combination 1024 * (1 + u) * ev
    have eZ : (bb bC 1 4 0 1).Z.r u v = 1024 * (a + b + 2) * ((1 + u) * (1 + v)) := by
      simp only [bb, bC, lin, o1, PE.r]; push_cast; rw [eu]; linear_combination 1024 * (1 + u) * ev
    exact acc0 a0 hb h0 h1 hx' (go kC1 hu hv a0 (by rw [eK]; positivity) (by rw [eZ]; positivity) (by rw [eX]; positivity)
      (by rw [eA, eK]) (by rw [eB, eK]) (by rw [eX, eZ, mul_div_mul_right _ _ (by positivity)]))
  · have eA : (ub bC 4 0 1).A.r (a - 4) v = a * (1 + v) := by simp [ub, bC, lin, o1, PE.r]
    have eB : (ub bC 4 0 1).B.r (a - 4) v = b * (1 + v) := by
      simp only [ub, bC, lin, PE.r]; push_cast; linear_combination ev
    have eK : (ub bC 4 0 1).K.r (a - 4) v = 1 + v := by simp [ub, bC, lin, o1, PE.r]
    have eX : (ub bC 4 0 1).X.r (a - 4) v = (1024 * (a + b) - 1021) * (1 + v) := by
      simp only [ub, bC, lin, o1, PE.r]; push_cast; linear_combination 1024 * ev
    have eZ : (ub bC 4 0 1).Z.r (a - 4) v = 1024 * (a + b + 2) * (1 + v) := by
      simp only [ub, bC, lin, o1, PE.r]; push_cast; linear_combination 1024 * ev
    exact acc0 a0 hb h0 h1 hx' (go kC2 (sub_nonneg.2 h) hv a0 (by rw [eK]; positivity) (by rw [eZ]; positivity) (by rw [eX]; positivity)
      (by rw [eA, eK]) (by rw [eB, eK]) (by rw [eX, eZ, mul_div_mul_right _ _ (by positivity)]))

theorem acc_S (ha : 0 < a) (ha1 : a < 1) (hr : 2 ≤ a + b) (h0 : 0 < x) (h1 : x < 1) (hx : x * (a + b + 2) ≤ 3 * (1025 / 1024)) :
    |betainc a b x - ap a b x| ≤ 1 / 2 ^ 32 * betainc a b x := by
  have hb : 0 < b := by linarith only [ha1, hr]
  have p : 0 < a + b + 2 := by linarith only [hr]
  have hx' : x ≤ 3075 / (1024 * (a + b + 2)) := by rw [le_div_iff₀ (by positivity)]; linarith only [hx]
  obtain ⟨u, hu, eu⟩ := par ha.le ha1
  rw [zero_add, one_mul] at eu
  have hv : 0 ≤ a + b - 2 := by linarith only [hr]
  have eA : eS.A.r u (a + b - 2) = a * (1 + u) := by simp only [eS, bS, PE.r]; exact eu
  have eB : eS.B.r u (a + b - 2) = b * (1 + u) := by
    simp only [eS, bS, lin, o1, PE.r]; push_cast; linear_combination -eu
  have eK : eS.K.r u (a + b - 2) = 1 + u := by simp [eS, bS, lin, o1, PE.r]
  have eX : eS.X.r u (a + b - 2) = 3075 * (1 + u) := by simp [eS, bS, lin, o1, PE.r]
  have eZ : eS.Z.r u (a + b - 2) = 1024 * (a + b + 2) * (1 + u) := by
    simp only [eS, bS, lin, o1, PE.r]; push_cast; ring
  refine accw ha hb h0 h1 hx' ?_ (go kS hu hv ha (by rw [eK]; positivity) (by rw [eZ]; positivity) (by rw [eX]; positivity)
    (by rw [eA, eK]) (by rw [eB, eK]) (by rw [eX, eZ, mul_div_mul_right _ _ (by positivity)]))
  have h2 : 4 * x ≤ x * (a + b + 2) := by nlinarith only [h0, hr]
  push_cast; linarith only [h2, hx, ha]
end

end Mathri.Special.BetaincReg
