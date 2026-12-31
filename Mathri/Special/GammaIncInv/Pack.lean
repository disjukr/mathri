/-
Polynomials of `Cheb.lean` as single integers: `pack X Y p` is the value at `z = X`, `t = Y`. With `X = 2h` a power of two above twice every
coefficient and `Y = X^m`, `m` at least the length of the rows, the coefficients are the signed digits of the value (`ev_unpack`). So
the kernel gets a polynomial that is an expression in others from a few products of integers, instead of one for each pair of
coefficients.
-/
module

public import Mathri.Special.GammaInc.Sym
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc.Cheb

/-- `Σ Y^k·r_k(X)`. -/
def pack (X Y : Int) (p : Poly) : Int := rat Y (pmap1 X p)
where
  /-- The rows at `X`. -/
  pmap1 (X : Int) : Poly → Row
    | [] => []
    | r :: p => rat X r :: pmap1 X p

theorem pack_cast (X Y : Int) : ∀ p : Poly, (pack X Y p : ℝ) = ev p Y X
  | [] => by simp [pack, pack.pmap1, rat, ev]
  | r :: p => by
    have := pack_cast X Y p
    simp only [pack] at this
    simp only [pack, pack.pmap1, rat, ev, rv_rat]
    push_cast; rw [this]

/-- The signed digits of `N` in base `2h`, `n` of them. -/
def digs (h : Int) : ℕ → Int → Row
  | 0, _ => []
  | n + 1, N => ((N + h) % (2 * h) - h) :: digs h n ((N + h) / (2 * h))

def unpack (h : Int) (H : Int) (n m : ℕ) (N : Int) : Poly := (digs H n N).map (digs h m)

/-- Every coefficient is below `h`, and there are at most `n`. -/
def Small (h : Int) : ℕ → Row → Prop
  | _, [] => True
  | 0, _ :: _ => False
  | n + 1, a :: p => |a| < h ∧ Small h n p

theorem digs_zero {h : Int} (hh : 0 < h) (z : ℝ) : ∀ n, rv (digs h n 0) z = 0
  | 0 => rfl
  | n + 1 => by
    have e1 : (0 + h) % (2 * h) = h := by rw [zero_add]; exact Int.emod_eq_of_lt hh.le (by linarith only [hh])
    have e2 : (0 + h) / (2 * h) = 0 := by rw [zero_add]; exact Int.ediv_eq_zero_of_lt hh.le (by linarith only [hh])
    simp only [digs, rv, e1, e2, digs_zero hh z n]; simp

theorem digit {h a N : Int} (ha : |a| < h) : (a + 2 * h * N + h) % (2 * h) - h = a ∧ (a + 2 * h * N + h) / (2 * h) = N := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  have e : a + 2 * h * N + h = (a + h) + 2 * h * N := by ring
  have h3 : 0 < 2 * h := by linarith only [h1, h2]
  constructor
  · rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith only [h1]) (by linarith only [h2])]; ring
  · rw [e, Int.add_mul_ediv_left _ _ h3.ne', Int.ediv_eq_zero_of_lt (by linarith only [h1]) (by linarith only [h2]), zero_add]

theorem rv_digs {h : Int} (hh : 0 < h) (z : ℝ) : ∀ (n : ℕ) (r : Row), Small h n r → rv (digs h n (rat (2 * h) r)) z = rv r z
  | n, [], _ => by simp only [rat, digs_zero hh, rv]
  | 0, _ :: _, H => H.elim
  | n + 1, a :: p, H => by
    obtain ⟨e1, e2⟩ := digit (N := rat (2 * h) p) H.1
    simp only [rat, digs, rv, e1, e2, rv_digs hh z n p H.2]

/-- The value of a row of small coefficients. -/
theorem rat_small {h : Int} (hh : 0 < h) : ∀ (n : ℕ) (r : Row), Small h n r → 2 * |rat (2 * h) r| < (2 * h) ^ n
  | n, [], _ => by simp only [rat, abs_zero, mul_zero]; positivity
  | 0, _ :: _, H => H.elim
  | n + 1, a :: p, H => by
    have h1 := rat_small hh n p H.2
    have h2 := abs_add_le a (2 * h * rat (2 * h) p)
    rw [abs_mul, abs_of_pos (by linarith only [hh] : 0 < 2 * h)] at h2
    have h3 : 2 * |rat (2 * h) p| + 1 ≤ (2 * h) ^ n := h1
    have h4 := mul_le_mul_of_nonneg_left h3 hh.le
    have h5 := H.1
    rw [pow_succ]
    simp only [rat]
    nlinarith only [h2, h4, h5]

/-- `n` rows at most, of `m` coefficients below `h`. -/
def PSmall (h : Int) (m : ℕ) : ℕ → Poly → Prop
  | _, [] => True
  | 0, _ :: _ => False
  | n + 1, r :: p => Small h m r ∧ PSmall h m n p

theorem unpack_zero {h H : Int} (hh : 0 < h) (hH : 0 < H) (m : ℕ) (t z : ℝ) : ∀ n, ev ((digs H n 0).map (digs h m)) t z = 0
  | 0 => rfl
  | n + 1 => by
    have e1 : (0 + H) % (2 * H) = H := by rw [zero_add]; exact Int.emod_eq_of_lt hH.le (by linarith only [hH])
    have e2 : (0 + H) / (2 * H) = 0 := by rw [zero_add]; exact Int.ediv_eq_zero_of_lt hH.le (by linarith only [hH])
    simp only [digs, List.map, ev, e1, e2, unpack_zero hh hH m t z n, sub_self, digs_zero hh]; simp

/-- **The digits are the coefficients.** -/
theorem ev_unpack {h H : Int} (hh : 0 < h) {m : ℕ} (e : 2 * H = (2 * h) ^ m) (t z : ℝ) :
    ∀ (n : ℕ) (p : Poly), PSmall h m n p → ev (unpack h H n m (pack (2 * h) (2 * H) p)) t z = ev p t z
  | n, [], _ => by
    have hH : 0 < H := by have : 0 < (2 * h) ^ m := by positivity
                          linarith only [this, e]
    simp only [unpack, pack, pack.pmap1, rat, unpack_zero hh hH, ev]
  | 0, _ :: _, H => H.elim
  | n + 1, r :: p, G => by
    have k := rat_small hh m r G.1
    rw [← e] at k
    obtain ⟨e1, e2⟩ := digit (N := rat (2 * H) (pack.pmap1 (2 * h) p)) (by linarith only [k] : |rat (2 * h) r| < H)
    have ih := ev_unpack hh e t z n p G.2
    simp only [unpack, pack] at ih
    simp only [unpack, pack, pack.pmap1, rat, digs, List.map, ev, e1, e2, ih, rv_digs hh z m r G.1]

/-! ## Bounds of the coefficients -/

/-- The sum of the magnitudes. -/
def rn : Row → Nat
  | [] => 0
  | a :: p => a.natAbs + rn p
def pn : Poly → Nat
  | [] => 0
  | r :: p => rn r + pn p

/-- At most `m` coefficients with the sum of the magnitudes `≤ B`. -/
def RB (m B : ℕ) (r : Row) : Prop := r.length ≤ m ∧ rn r ≤ B
/-- At most `n` rows of at most `m` coefficients, with the sum of all magnitudes `≤ B`. -/
def PB (n m B : ℕ) (p : Poly) : Prop := p.length ≤ n ∧ (∀ r ∈ p, r.length ≤ m) ∧ pn p ≤ B

theorem length_radd : ∀ p q : Row, (radd p q).length = max p.length q.length
  | [], q => by simp [radd]
  | a :: p, [] => by simp [radd]
  | a :: p, b :: q => by simp only [radd, List.length_cons, length_radd p q]; omega

theorem rn_radd : ∀ p q : Row, rn (radd p q) ≤ rn p + rn q
  | [], q => by simp [radd, rn]
  | a :: p, [] => by simp [radd, rn]
  | a :: p, b :: q => by simp only [radd, rn]; have := rn_radd p q; have := Int.natAbs_add_le a b; omega

theorem length_rsc (c : Int) : ∀ p : Row, (rsc c p).length = p.length
  | [] => rfl
  | a :: p => by simp [rsc, length_rsc c p]

theorem rn_rsc (c : Int) : ∀ p : Row, rn (rsc c p) = c.natAbs * rn p
  | [] => by simp [rsc, rn]
  | a :: p => by simp only [rsc, rn, rn_rsc c p, Int.natAbs_mul]; ring

theorem length_rprod : ∀ p q : Row, (rprod p q).length ≤ p.length + q.length
  | [], q => by simp [rprod]
  | a :: p, q => by
    have := length_rprod p q
    simp only [rprod, length_radd, length_rsc, List.length_cons]; omega

theorem rn_rprod : ∀ p q : Row, rn (rprod p q) ≤ rn p * rn q
  | [], q => by simp [rprod, rn]
  | a :: p, q => by
    have h1 := rn_radd (rsc a q) (0 :: rprod p q)
    have h2 := rn_rprod p q
    simp only [rprod, rn, rn_rsc] at h1 ⊢
    rw [Nat.add_mul]
    simp only [Int.natAbs_zero, Nat.zero_add] at h1
    omega

theorem pmap_eq (f : Row → Row) : ∀ p : Poly, pmap f p = p.map f
  | [] => rfl
  | r :: p => by simp only [pmap, List.map, pmap_eq f p]

theorem PB.add {n m B n' m' B' : ℕ} : ∀ {p q : Poly}, PB n m B p → PB n' m' B' q → PB (max n n') (max m m') (B + B') (padd p q)
  | [], q, _, h => ⟨h.1.trans (le_max_right _ _), fun r hr => (h.2.1 r hr).trans (le_max_right _ _), h.2.2.trans (by omega)⟩
  | a :: p, [], h, _ => ⟨h.1.trans (le_max_left _ _), fun r hr => (h.2.1 r hr).trans (le_max_left _ _), h.2.2.trans (by omega)⟩
  | a :: p, b :: q, h, h' => by
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨g1, g2, g3⟩ := h'
    simp only [List.length_cons, pn] at h1 h3 g1 g3
    have ih := PB.add (p := p) (q := q) (n := n - 1) (n' := n' - 1) (m := m) (m' := m') (B := B - rn a) (B' := B' - rn b)
      ⟨by omega, fun r hr => h2 r (List.mem_cons_of_mem _ hr), by omega⟩ ⟨by omega, fun r hr => g2 r (List.mem_cons_of_mem _ hr), by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · have := ih.1
      simp only [padd, List.length_cons]; omega
    · intro r hr
      simp only [padd, List.mem_cons] at hr
      rcases hr with rfl | hr
      · rw [length_radd]; exact max_le_max (h2 a (by simp)) (g2 b (by simp))
      · exact ih.2.1 r hr
    · have := ih.2.2
      have := rn_radd a b
      simp only [padd, pn]; omega

theorem PB.map {n m B : ℕ} {f : Row → Row} {m' c : ℕ} (h1 : ∀ r : Row, r.length ≤ m → (f r).length ≤ m') (h2 : ∀ r, rn (f r) ≤ c * rn r) :
    ∀ {p : Poly}, PB n m B p → PB n m' (c * B) (pmap f p) := by
  intro p h
  refine ⟨by rw [pmap_eq]; simpa using h.1, fun r hr => ?_, ?_⟩
  · rw [pmap_eq, List.mem_map] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    exact h1 s (h.2.1 s hs)
  · refine le_trans ?_ (Nat.mul_le_mul_left c h.2.2)
    clear h
    induction p with
    | nil => simp [pmap, pn]
    | cons r p ih => simp only [pmap, pn, Nat.mul_add]; exact Nat.add_le_add (h2 r) ih

theorem PB.sc {n m B : ℕ} (c : Int) {p : Poly} (h : PB n m B p) : PB n m (c.natAbs * B) (pmap (rsc c) p) :=
  h.map (fun r hr => by rwa [length_rsc]) (fun r => (rn_rsc c r).le)

theorem PB.shift {n m B : ℕ} {p : Poly} (h : PB n m B p) : PB (n + 1) m B ([] :: p) :=
  ⟨by simpa using h.1, fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · simp
    · exact h.2.1 r hr, by simpa [pn, rn] using h.2.2⟩

theorem PB.mono {n m B n' m' B' : ℕ} {p : Poly} (h : PB n m B p) (h1 : n ≤ n') (h2 : m ≤ m') (h3 : B ≤ B') : PB n' m' B' p :=
  ⟨h.1.trans h1, fun r hr => (h.2.1 r hr).trans h2, h.2.2.trans h3⟩

theorem PB.pt {n m B : ℕ} (a b : Int) {p : Poly} (h : PB n m B p) : PB (n + 1) m ((a.natAbs + b.natAbs) * B) (pt a b p) :=
  ((h.sc a).add (h.sc b).shift).mono (by omega) (by omega) (by rw [Nat.add_mul])

theorem PB.prod {n' m' B' : ℕ} : ∀ {n m B : ℕ} {p q : Poly}, PB n m B p → PB n' m' B' q → PB (n + n') (m + m') (B * B') (pprod p q)
  | _, _, _, [], _, _, _ => ⟨by simp [pprod], by simp [pprod], by simp [pprod, pn]⟩
  | 0, _, _, r :: p, _, h, _ => absurd h.1 (by simp)
  | n + 1, m, B, r :: p, q, h, h' => by
    obtain ⟨h1, h2, h3⟩ := h
    simp only [List.length_cons, pn] at h1 h3
    have k1 : PB n' (m + m') (rn r * B') (pmap (rprod r) q) :=
      h'.map (fun s hs => (length_rprod r s).trans (Nat.add_le_add (h2 r (by simp)) hs)) (fun s => rn_rprod r s)
    have k2 := (PB.prod (p := p) (n := n) (m := m) (B := pn p) ⟨by omega, fun s hs => h2 s (List.mem_cons_of_mem _ hs), le_rfl⟩ h').shift
    refine (k1.add k2).mono (by omega) (by omega) ?_
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ h3

theorem rn_small {B : ℕ} {h : Int} (hB : (B : Int) < h) : ∀ {m : ℕ} {r : Row}, r.length ≤ m → rn r ≤ B → Small h m r
  | _, [], _, _ => by simp [Small]
  | 0, _ :: _, h, _ => absurd h (by simp)
  | m + 1, a :: r, h1, h2 => by
    simp only [List.length_cons, rn] at h1 h2
    refine ⟨?_, rn_small hB (by omega) (by omega)⟩
    rw [Int.abs_eq_natAbs]; omega

theorem PB.small {m B : ℕ} {h : Int} (hB : (B : Int) < h) : ∀ {n : ℕ} {p : Poly}, PB n m B p → PSmall h m n p
  | _, [], _ => by simp [PSmall]
  | 0, _ :: _, h => absurd h.1 (by simp)
  | n + 1, r :: p, h => by
    obtain ⟨h1, h2, h3⟩ := h
    simp only [List.length_cons, pn] at h1 h3
    exact ⟨rn_small hB (h2 r (by simp)) (by omega), PB.small hB ⟨by omega, fun s hs => h2 s (List.mem_cons_of_mem _ hs), by omega⟩⟩

theorem PB.self (p : Poly) (m : ℕ) (h : p.all (fun r => decide (r.length ≤ m)) = true) : PB p.length m (pn p) p :=
  ⟨le_rfl, fun r hr => by simpa using List.all_eq_true.1 h r hr, le_rfl⟩

end Mathri.Special.GammaInc.Cheb
