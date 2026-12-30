/-
A bound of a rational polynomial on `[a, a + m·w]`, cut into `m` pieces (`pbnd`, `abs_pv_le_pbnd`):
on each, the sum of the magnitudes of the coefficients around its centre, in units of its half-
width.

The value is that of Taylor's shift in `ℚ`, whose `n²` operations a piece are the kernel's slowest
way to it. Here the coefficients are integers over a common denominator (`hom`), and Horner's scheme
runs once a piece on one integer, the polynomial of the piece at a large power of two `Y` (`hnZ`):
its digits in base `Y` are the coefficients, each less than `Y/2` in magnitude (`hnA`), so that
adding `Y/2` to every digit (`off`) leaves them natural numbers (`dgs`). The kernel does all this
with its arithmetic of literals.
-/
module

public import Mathri.Real.ListPoly
public import Mathri.Real.PolyBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Real

open Mathri.Poly (ev forceN forceZ force forceN_eq forceZ_eq force_eq add smul mulLin l1 ev_add ev_mulLin ev_le_l1)

/-! ## Integer coefficients -/

/-- A common denominator. -/
def cden : List ℚ → ℕ
  | [] => 1
  | q :: p => forceN (cden p) fun D => Nat.mul D (Nat.div q.den (Nat.gcd D q.den))

private theorem cden_cons (q : ℚ) (p : List ℚ) : cden (q :: p) = Nat.lcm (cden p) q.den := by
  rw [cden, forceN_eq, Nat.lcm]
  exact (Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)).symm

private theorem cden_pos : ∀ p : List ℚ, 0 < cden p
  | [] => Nat.one_pos
  | q :: p => by rw [cden_cons]; exact Nat.lcm_pos (cden_pos p) q.den_pos

private theorem dvd_cden : ∀ p : List ℚ, ∀ q ∈ p, q.den ∣ cden p
  | [], _, h => absurd h List.not_mem_nil
  | r :: p, q, h => by
    rw [cden_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.dvd_lcm_right _ _
    · exact (dvd_cden p q h).trans (Nat.dvd_lcm_left _ _)

/-- `D·q`, for a multiple `D` of its denominator. -/
def toZ (D : ℕ) (q : ℚ) : ℤ := Int.mul q.num (Nat.div D q.den : ℕ)

private theorem toZ_cast {D : ℕ} {q : ℚ} (h : q.den ∣ D) : (toZ D q : ℝ) = q * D := by
  obtain ⟨k, rfl⟩ := h
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have e : toZ (q.den * k) q = q.num * k := by
    show q.num * ((q.den * k / q.den : ℕ) : ℤ) = _
    rw [Nat.mul_div_cancel_left _ q.den_pos]
  rw [e, Rat.cast_def q]
  push_cast
  field_simp

/-- The coefficients of `D·N^(n-1)·p(·/N)`, `n` the length of `p`. -/
def hom (D N : ℕ) : List ℚ → List ℤ
  | [] => []
  | q :: p => Int.mul (toZ D q) (Nat.pow N p.length : ℕ) :: hom D N p

private theorem hom_length (D N : ℕ) : ∀ p, (hom D N p).length = p.length
  | [] => rfl
  | _ :: p => by rw [hom, List.length_cons, hom_length D N p, List.length_cons]

private theorem hom_ev {D : ℕ} (N : ℕ) (x : ℝ) : ∀ p : List ℚ, (∀ q ∈ p, q.den ∣ D) →
    N * ev (hom D N p) (N * x) = D * N ^ p.length * pv p x
  | [], _ => by simp [hom, ev]
  | q :: p, h => by
    have ih := hom_ev N x p fun r hr => h r (List.mem_cons_of_mem _ hr)
    have e : ((Int.mul (toZ D q) (Nat.pow N p.length : ℕ) : ℤ) : ℝ) = q * D * N ^ p.length := by
      rw [show Int.mul (toZ D q) (Nat.pow N p.length : ℕ) = toZ D q * ((N ^ p.length : ℕ) : ℤ) from rfl]
      push_cast [toZ_cast (h q List.mem_cons_self)]
      ring
    rw [hom, ev, e, pv_cons, List.length_cons, pow_succ]
    linear_combination (N : ℝ) * x * ih

/-! ## A piece -/

/-- The coefficients of `q(C + H·s)` in `s`. -/
private def shf (C H : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: q => add [c] (mulLin C H (shf C H q))

private theorem ev_shf (C H : ℤ) (s : ℝ) : ∀ q : List ℤ, ev (shf C H q) s = ev q (C + H * s)
  | [] => rfl
  | c :: q => by rw [shf, ev_add, ev_mulLin, ev_shf C H s q, ev, ev, ev]; ring

private theorem add_length : ∀ p q : List ℤ, (add p q).length = max p.length q.length
  | [], q => by simp [add]
  | _ :: _, [] => by simp [add]
  | a :: p, b :: q => by simp [add, add_length p q]

private theorem shf_length (C H : ℤ) : ∀ q : List ℤ, (shf C H q).length = q.length
  | [] => rfl
  | c :: q => by simp [shf, mulLin, smul, add_length, shf_length C H q]

private theorem l1_add : ∀ p q : List ℤ, l1 (add p q) ≤ l1 p + l1 q
  | [], q => by simp [add, l1]
  | a :: p, [] => by simp [add, l1]
  | a :: p, b :: q => by
    have := l1_add p q
    have t := Int.natAbs_add_le a b
    show (a + b).natAbs + l1 (add p q) ≤ (a.natAbs + l1 p) + (b.natAbs + l1 q)
    omega

private theorem l1_smul (c : ℤ) : ∀ p : List ℤ, l1 (smul c p) = c.natAbs * l1 p
  | [] => rfl
  | a :: p => by
    have := l1_smul c p
    show (c * a).natAbs + l1 (smul c p) = c.natAbs * (a.natAbs + l1 p)
    rw [this, Int.natAbs_mul, mul_add]

/-- Horner's scheme on the magnitudes. -/
def hnA (x : ℕ) : List ℤ → ℕ
  | [] => 0
  | c :: p => forceN (hnA x p) fun h => Nat.add c.natAbs (Nat.mul x h)

private theorem hnA_cons (x : ℕ) (c : ℤ) (p : List ℤ) : hnA x (c :: p) = c.natAbs + x * hnA x p := by
  rw [hnA, forceN_eq]; rfl

private theorem l1_shf {C H : ℤ} {x : ℕ} (h : C.natAbs + H.natAbs ≤ x) : ∀ q : List ℤ, l1 (shf C H q) ≤ hnA x q
  | [] => le_rfl
  | c :: q => by
    have a := l1_add [c] (mulLin C H (shf C H q))
    have b := l1_add (smul C (shf C H q)) (0 :: smul H (shf C H q))
    have e : l1 (0 :: smul H (shf C H q)) = l1 (smul H (shf C H q)) := Nat.zero_add _
    have k := Nat.mul_le_mul h (l1_shf h q)
    rw [e, l1_smul, l1_smul, ← add_mul] at b
    rw [shf, hnA_cons]
    exact a.trans (Nat.add_le_add (le_of_eq rfl) (b.trans k))

/-- `k (q u)`, by Horner's scheme. -/
def hnZ {α : Type} (u : ℤ) : List ℤ → (ℤ → α) → α
  | [], k => k 0
  | c :: p, k => hnZ u p fun h => forceZ (Int.add c (Int.mul u h)) k

/-- The value at an integer. -/
private def evZ (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: p => c + x * evZ x p

private theorem evZ_cast (x : ℤ) : ∀ p : List ℤ, (evZ x p : ℝ) = ev p x
  | [] => by simp [evZ, ev]
  | c :: p => by rw [evZ, ev, ← evZ_cast x p]; push_cast; rfl

private theorem hnZ_eq {α : Type} (u : ℤ) : ∀ (p : List ℤ) (k : ℤ → α), hnZ u p k = k (evZ u p)
  | [], _ => rfl
  | c :: p, k => by rw [hnZ, hnZ_eq u p, forceZ_eq]; rfl

private theorem evZ_shf (C H Y : ℤ) (q : List ℤ) : evZ Y (shf C H q) = evZ (C + H * Y) q := by
  have h := ev_shf C H Y q
  have e : (C : ℝ) + H * Y = ((C + H * Y : ℤ) : ℝ) := by push_cast; rfl
  rw [e, ← evZ_cast, ← evZ_cast] at h
  exact_mod_cast h

/-! ## The digits -/

/-- `h·(1 + Y + … + Y^(n-1))`. -/
def off (Y h : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => forceN (off Y h n) fun o => Nat.add h (Nat.mul Y o)

private theorem off_succ (Y h n : ℕ) : off Y h (n + 1) = h + Y * off Y h n := by rw [off, forceN_eq]; rfl

/-- `b` plus the magnitudes of the `n` digits of `W` in base `Y`, less `h` each. -/
def dgs (Y h : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | n + 1, W, b => forceN (Nat.mod W Y) fun d => forceN (Nat.add b (Nat.add (Nat.sub d h) (Nat.sub h d))) fun b =>
      forceN (Nat.div W Y) fun W => dgs Y h n W b

private theorem dgs_succ (Y h n W b : ℕ) : dgs Y h (n + 1) W b = dgs Y h n (W / Y) (b + (W % Y - h + (h - W % Y))) := by
  simp only [dgs, forceN_eq]; rfl

private theorem dgs_spec {Y h : ℕ} (hY : Y = 2 * h) : ∀ (l : List ℤ) (W b : ℕ), l1 l < h →
    (W : ℤ) = evZ Y l + off Y h l.length → dgs Y h l.length W b = b + l1 l
  | [], _, _, _, _ => rfl
  | c :: l, W, b, hl, e => by
    have hl' : c.natAbs + l1 l < h := hl
    rw [List.length_cons, off_succ, evZ] at e
    push_cast at e
    -- the digit is `c + h`, and the rest has the same form
    have e1 : (W : ℤ) = (c + h) + Y * (evZ Y l + off Y h l.length) := by linear_combination e
    have d0 : 0 ≤ c + h := by omega
    have d1 : c + h < (Y : ℤ) := by omega
    have m : (W : ℤ) % Y = c + h := by rw [e1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt d0 d1]
    have q : (W : ℤ) / Y = evZ Y l + off Y h l.length := by
      rw [e1, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt d0 d1, zero_add]
    rw [List.length_cons, dgs_succ, dgs_spec hY l _ _ (by omega) (by push_cast; exact q)]
    have m' : ((W % Y : ℕ) : ℤ) = c + h := by push_cast; exact m
    show _ = b + (c.natAbs + l1 l)
    omega

/-! ## The bound -/

/-- The largest of `b` and the sums of `m` pieces from the one at `u = C + H·Y`, `H2 = 2H` between two. -/
def pcs (q : List ℤ) (n Y h O : ℕ) (H2 : ℤ) : ℕ → ℤ → ℕ → ℕ
  | 0, _, b => b
  | m + 1, u, b => hnZ u q fun W => forceN (dgs Y h n (Int.toNat (Int.add W O)) 0) fun s =>
      forceN (bif Nat.ble s b then b else s) fun b => forceZ (Int.add u H2) fun u => pcs q n Y h O H2 m u b

private theorem pcs_succ (q : List ℤ) (n Y h O : ℕ) (H2 : ℤ) (m : ℕ) (u : ℤ) (b : ℕ) : pcs q n Y h O H2 (m + 1) u b =
    pcs q n Y h O H2 m (u + H2) (max b (dgs Y h n (evZ u q + O).toNat 0)) := by
  rw [pcs, hnZ_eq]
  simp only [forceN_eq, forceZ_eq]
  congr 1
  rw [show (evZ u q).add O = evZ u q + O from rfl]
  generalize dgs Y h n _ 0 = s
  cases hs : Nat.ble s b
  · have : ¬ s ≤ b := fun k => by have k := Nat.ble_eq_true_of_le k; rw [hs] at k; cases k
    exact (max_eq_right (Nat.le_of_not_le this)).symm
  · exact (max_eq_left (Nat.le_of_ble_eq_true hs)).symm

private theorem le_pcs (q : List ℤ) (n Y h O : ℕ) (H2 : ℤ) : ∀ (m : ℕ) (u : ℤ) (b : ℕ), b ≤ pcs q n Y h O H2 m u b
  | 0, _, _ => le_rfl
  | m + 1, u, b => by rw [pcs_succ]; exact (le_max_left _ _).trans (le_pcs q n Y h O H2 m _ _)

private theorem pcs_spec {q : List ℤ} {Y h : ℕ} {H : ℤ} (hY : Y = 2 * h) : ∀ (m : ℕ) (C : ℤ) (b : ℕ),
    (∀ i < m, l1 (shf (C + 2 * i * H) H q) < h) →
    ∀ i < m, l1 (shf (C + 2 * i * H) H q) ≤ pcs q q.length Y h (off Y h q.length) (2 * H) m (C + H * Y) b
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, C, b, hl, i, hi => by
    rw [pcs_succ, show C + H * Y + 2 * H = (C + 2 * H) + H * Y by ring]
    have next : ∀ j : ℕ, C + 2 * H + 2 * j * H = C + 2 * (j + 1 : ℕ) * H := fun j => by push_cast; ring
    cases i with
    | zero =>
      refine le_trans ?_ (le_pcs _ _ _ _ _ _ _ _ _)
      have k := hl 0 (Nat.succ_pos m)
      rw [show C + 2 * (0 : ℕ) * H = C by push_cast; ring] at k ⊢
      have nn : ∀ l : List ℤ, l1 l < h → 0 ≤ evZ Y l + off Y h l.length := by
        intro l
        induction l with
        | nil => intro _; simp [evZ, off]
        | cons c l ih =>
          intro hc
          have hc' : c.natAbs + l1 l < h := hc
          have := mul_nonneg (Int.natCast_nonneg Y) (ih (by omega))
          rw [List.length_cons, off_succ, evZ]; push_cast
          linarith only [this, show 0 ≤ c + h by omega]
      have := dgs_spec hY (shf C H q) (evZ (C + H * Y) q + off Y h q.length).toNat 0 k (by
        have t := nn _ k
        rw [evZ_shf, shf_length] at t
        rw [Int.toNat_of_nonneg t, evZ_shf, shf_length])
      rw [shf_length, Nat.zero_add] at this
      exact this ▸ le_max_right _ _
    | succ i =>
      have := pcs_spec hY m (C + 2 * H) (max b (dgs Y h q.length (evZ (C + H * Y) q + off Y h q.length).toNat 0))
        (fun j hj => by rw [next]; exact hl _ (Nat.succ_lt_succ hj)) i (Nat.lt_of_succ_lt_succ hi)
      rwa [next] at this

/-- The largest of the bounds on `m` pieces of width `w` from `a` (one if `m = 0`), each around its centre. -/
def pbnd (p : List ℚ) (a w : ℚ) (m : ℕ) : ℚ :=
  forceN (cden p) fun D => forceN (cden [a, w / 2]) fun N => force (hom D N p) fun q =>
  forceZ (toZ N a) fun A => forceZ (toZ N (w / 2)) fun H => forceN (Nat.add (Nat.pred m) 1) fun m =>
  forceN (Nat.pow 2 (Nat.add (Nat.log2 (hnA (Nat.add A.natAbs (Nat.mul (Nat.mul 2 m) H.natAbs)) q)) 1)) fun h =>
  forceN (Nat.mul 2 h) fun Y => forceN (off Y h q.length) fun O =>
  forceN (pcs q q.length Y h O (Int.mul 2 H) m (Int.add (Int.add A H) (Int.mul H Y)) 0) fun b =>
    (b : ℚ) / ((Nat.mul D (Nat.pow N (Nat.pred q.length)) : ℕ) : ℚ)

/-- **`p` on `[a, a + m·w]`.** -/
theorem abs_pv_le_pbnd (p : List ℚ) {w : ℚ} (hw : 0 ≤ w) (m : ℕ) (a : ℚ) {s : ℝ} (h1 : (a : ℝ) ≤ s)
    (h2 : s ≤ a + m * w) :
    |pv p s| ≤ pbnd p a w m := by
  cases p with
  | nil => simp only [pbnd, forceN_eq, forceZ_eq, force_eq, pv_nil, abs_zero]; exact_mod_cast by positivity
  | cons c₀ p₀ =>
  set p := c₀ :: p₀ with hp
  simp only [pbnd, forceN_eq, forceZ_eq, force_eq]
  have hD := cden_pos p
  have hN := cden_pos [a, w / 2]
  have hA := toZ_cast (dvd_cden [a, w / 2] a List.mem_cons_self)
  have hH := toZ_cast (dvd_cden [a, w / 2] (w / 2) (by simp))
  have hom := hom_ev (cden [a, w / 2]) s p (dvd_cden p)
  have hlen := hom_length (cden p) (cden [a, w / 2]) p
  generalize cden p = D at *
  generalize cden [a, w / 2] = N at *
  generalize Mathri.Real.hom D N p = q at *
  generalize toZ N a = A at *
  generalize toZ N (w / 2) = H at *
  obtain ⟨n, hn, hm⟩ : ∃ n, Nat.add (Nat.pred m) 1 = n + 1 ∧ (m : ℝ) ≤ (n + 1 : ℕ) :=
    ⟨m.pred, rfl, by exact_mod_cast (by cases m <;> simp : m ≤ m.pred + 1)⟩
  rw [hn]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hw' : (0 : ℝ) ≤ w := by exact_mod_cast hw
  push_cast at hH
  have H0 : 0 ≤ H := by
    have : (0 : ℝ) ≤ H := by rw [hH]; positivity
    exact_mod_cast this
  set S := hnA (Nat.add A.natAbs (Nat.mul (Nat.mul 2 (n + 1)) H.natAbs)) q with hS
  set h := Nat.pow 2 (Nat.add (Nat.log2 S) 1) with hh
  have hSh : S < h := Nat.lt_log2_self
  -- the pieces' coefficients are below `h`
  have small : ∀ i < n + 1, l1 (shf (A + H + 2 * i * H) H q) < h := fun i hi => by
    refine lt_of_le_of_lt (l1_shf ?_ q) hSh
    show _ ≤ A.natAbs + 2 * (n + 1) * H.natAbs
    obtain ⟨H, rfl⟩ := Int.eq_ofNat_of_zero_le H0
    have k : (i + 1) * H ≤ (n + 1) * H := Nat.mul_le_mul_right H hi
    have t := Int.natAbs_add_le A ((2 * i + 1) * H : ℕ)
    rw [show A + (H : ℤ) + 2 * i * H = A + (((2 * i + 1) * H : ℕ) : ℤ) by push_cast; ring]
    simp only [Int.natAbs_natCast] at t ⊢
    have e : (2 * i + 1) * H + H = 2 * ((i + 1) * H) := by ring
    have e' : 2 * (n + 1) * H = 2 * ((n + 1) * H) := by ring
    omega
  have spec := pcs_spec (Y := Nat.mul 2 h) rfl (n + 1) (A + H) 0 small
  rw [show Int.mul 2 H = 2 * H from rfl,
    show Int.add (Int.add A H) (Int.mul H (Nat.mul 2 h : ℕ)) = A + H + H * (Nat.mul 2 h : ℕ) from rfl]
  generalize pcs q q.length _ h _ _ _ _ 0 = b at *
  -- the piece of `s`
  obtain ⟨i, hi, t, ht, e⟩ : ∃ i < n + 1, ∃ t : ℝ, |t| ≤ 1 ∧
      (N : ℝ) * s = ((A + H + 2 * i * H : ℤ) : ℝ) + H * t := by
    rcases hw'.eq_or_lt with w0 | w0
    · refine ⟨0, Nat.succ_pos n, 0, by simp, ?_⟩
      have : s = a := le_antisymm (by rw [← w0, mul_zero, add_zero] at h2; exact h2) h1
      push_cast
      rw [this, hH, hA, ← w0]; ring
    · have hs : s ≤ a + (n + 1 : ℕ) * w := h2.trans (by gcongr)
      have x0 : 0 ≤ (s - a) / w := div_nonneg (sub_nonneg.2 h1) w0.le
      have x1 : (s - a) / w ≤ (n + 1 : ℕ) := by rw [div_le_iff₀ w0]; linarith only [hs]
      obtain ⟨i, hi, i0, i1⟩ : ∃ i < n + 1, (i : ℝ) ≤ (s - a) / w ∧ (s - a) / w ≤ i + 1 := by
        rcases x1.lt_or_eq with x1 | x1
        · exact ⟨⌊(s - a) / w⌋₊, (Nat.floor_lt x0).2 x1, Nat.floor_le x0, (Nat.lt_floor_add_one _).le⟩
        · exact ⟨n, Nat.lt_succ_self n, by rw [x1]; push_cast; linarith only, by rw [x1]; push_cast; exact le_rfl⟩
      refine ⟨i, hi, 2 * ((s - a) / w) - 2 * i - 1, by rw [abs_le]; constructor <;> linarith only [i0, i1], ?_⟩
      push_cast
      rw [hH, hA]
      field_simp
      ring
  have k : |ev q (N * s)| ≤ b := by
    rw [e, ← ev_shf]
    exact (ev_le_l1 _ ht).trans (by exact_mod_cast spec i hi)
  have hl : Nat.pred q.length + 1 = p.length := by rw [hlen, hp]; rfl
  rw [← hl, pow_succ] at hom
  have e2 : ev q (N * s) = D * N ^ (Nat.pred q.length) * pv p s := by
    apply mul_left_cancel₀ hN'.ne'
    rw [hom]; ring
  rw [e2, abs_mul, abs_of_pos (by positivity)] at k
  push_cast
  rw [le_div_iff₀ (by
    show (0 : ℝ) < ((D * N ^ (Nat.pred q.length) : ℕ) : ℝ)
    push_cast; positivity)]
  show |pv p s| * ((D * N ^ (Nat.pred q.length) : ℕ) : ℝ) ≤ b
  push_cast
  rw [mul_comm]; exact k

end Mathri.Real
