/-
The bound of a polynomial with integer coefficients on an interval, for the kernel (`supK`): the coefficients of
`p((u + v·z)/2^s)·2^(s·(k - 1))` as the digits of one integer, its value at `z = X = 2H`, so that Horner's rule is a multiplication a
step; then the sum of their magnitudes. The digits are the coefficients, as these are below `H`.
-/
module

public import Mathri.Special.Real.PolyIv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly

/-- `Σ c_i·X^i`. -/
def evI (X : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: p => c + X * evI X p

/-- `k (evI X p)`. -/
def evF {α : Type} (X : ℤ) : List ℤ → (ℤ → α) → α
  | [], k => k 0
  | c :: p, k => evF X p fun r => forceZ (Int.add c (Int.mul X r)) k

theorem evF_eq {α : Type} (X : ℤ) : ∀ (p : List ℤ) (k : ℤ → α), evF X p k = k (evI X p)
  | [], _ => rfl
  | c :: p, k => by rw [evF, evF_eq X p, forceZ_eq]; rfl

theorem evI_cast (X : ℤ) : ∀ p : List ℤ, ((evI X p : ℤ) : ℝ) = ev p X
  | [] => by simp [evI, ev]
  | c :: p => by rw [evI, ev]; push_cast; rw [evI_cast X p]

/-- The coefficients times the powers of `2^s`, the last by 1. -/
def scl (s : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: p => Int.mul c (Int.ofNat (Nat.pow 2 (Nat.mul s p.length))) :: scl s p

theorem evI_scl (s : ℕ) (u v X : ℤ) : ∀ p : List ℤ, evI (u + v * X) (scl s p) = evI X (comp s u v p)
  | [] => rfl
  | c :: p => by
    have h := evI_scl s u v X p
    have e : ((evI X (comp s u v (c :: p)) : ℤ) : ℝ) = ((evI (u + v * X) (scl s (c :: p)) : ℤ) : ℝ) := by
      rw [evI_cast, comp, force_eq, ev_add, ev_mulLin, ← evI_cast X (comp s u v p), ← h, scl, evI]
      push_cast [ev]; ring
    exact_mod_cast e.symm

private theorem l1_add : ∀ p q : List ℤ, l1 (add p q) ≤ l1 p + l1 q
  | [], q => by simp [add, l1]
  | a :: p, [] => by simp [add, l1]
  | a :: p, b :: q => by
    have h := l1_add p q
    have h' := Int.natAbs_add_le a b
    simp only [add, l1, Nat.add_eq, Int.add_def] at h h' ⊢; omega

private theorem l1_smul (c : ℤ) : ∀ p : List ℤ, l1 (smul c p) = c.natAbs * l1 p
  | [] => by simp [smul, l1]
  | a :: p => by
    have h := l1_smul c p
    simp only [smul, List.map_cons, l1, Nat.add_eq] at h ⊢
    rw [h, Int.natAbs_mul, Nat.mul_add]

theorem l1_comp {s : ℕ} {u v : ℤ} (h : u.natAbs + v.natAbs ≤ 2 ^ s) : ∀ p : List ℤ, 2 ^ s * l1 (comp s u v p) ≤ 2 ^ (s * p.length) * l1 p
  | [] => by simp [comp, l1]
  | c :: p => by
    have ih := l1_comp h p
    have h1 : l1 (comp s u v (c :: p)) ≤ c.natAbs * 2 ^ (s * p.length) + (u.natAbs + v.natAbs) * l1 (comp s u v p) := by
      rw [comp, force_eq, mulLin]
      refine (l1_add _ _).trans (Nat.add_le_add (le_of_eq ?_) ((l1_add _ _).trans (le_of_eq ?_)))
      · change (c * ((2 ^ (s * p.length) : ℕ) : ℤ)).natAbs + 0 = _
        rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.add_zero]
      · change _ + (Int.natAbs 0 + l1 _) = _
        rw [l1_smul, l1_smul, Int.natAbs_zero, Nat.zero_add, Nat.add_mul]
    have h2 : (u.natAbs + v.natAbs) * l1 (comp s u v p) ≤ 2 ^ (s * p.length) * l1 p := (Nat.mul_le_mul_right _ h).trans ih
    change _ ≤ _ * (c.natAbs + l1 p)
    rw [List.length_cons, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (s * p.length)), Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (h1.trans ?_)
    rw [Nat.mul_add, Nat.mul_comm c.natAbs]; exact Nat.add_le_add_left h2 _

theorem comp_length (s : ℕ) (u v : ℤ) : ∀ p : List ℤ, (comp s u v p).length = p.length
  | [] => rfl
  | c :: p => by
    have h := comp_length s u v p
    have ad : ∀ p q : List ℤ, (add p q).length = max p.length q.length := by
      intro p
      induction p with
      | nil => intro q; simp [add]
      | cons a p ih => intro q; cases q with
        | nil => simp [add]
        | cons b q => simp only [add, List.length_cons, ih]; omega
    rw [comp, force_eq, mulLin, ad, ad]
    simp only [smul, List.length_map, List.length_cons, List.length_nil, h]; omega

/-- `Σ_{i<k} H·X^i`. -/
def off (H X : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => forceN (off H X k) fun o => H + X * o

/-- The sum of the magnitudes of the `k` digits less `H`. -/
def dl1 (H X : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, W => forceN (Nat.mod W X) fun r => forceN (Nat.div W X) fun W => Nat.add (Nat.add (Nat.sub r H) (Nat.sub H r)) (dl1 H X k W)

theorem dl1_eq {H : ℕ} : ∀ (q : List ℤ) (W : ℕ), l1 q < H → (W : ℤ) = evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length →
    dl1 H (2 * H) q.length W = l1 q
  | [], _, _, _ => rfl
  | c :: q, W, h, hW => by
    have hc : c.natAbs + l1 q < H := h
    have ih := dl1_eq (H := H) q (W / (2 * H)) (by omega)
    rw [evI, List.length_cons, off, forceN_eq] at hW
    have e : (W : ℤ) = (c + H) + (2 * H : ℕ) * (evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length) := by
      rw [hW]; push_cast; ring
    have r0 : 0 ≤ c + H := by omega
    have r1 : c + H < ((2 * H : ℕ) : ℤ) := by omega
    have e1 : ((W % (2 * H) : ℕ) : ℤ) = c + H := by
      rw [Int.natCast_mod, e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt r0 r1]
    have e2 : ((W / (2 * H) : ℕ) : ℤ) = evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length := by
      rw [Int.natCast_div, e, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt r0 r1, zero_add]
    rw [List.length_cons, dl1, forceN_eq, forceN_eq]
    change (W % (2 * H) - H) + (H - W % (2 * H)) + dl1 H (2 * H) q.length (W / (2 * H)) = c.natAbs + l1 q
    rw [ih e2]; omega

/-- `k l`, with `l` evaluated first. -/
def forceNs {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | n :: l, k => forceN n fun n => forceNs l fun l => k (n :: l)

theorem forceNs_eq {α : Type} : ∀ (l : List ℕ) (k : List ℕ → α), forceNs l k = k l
  | [], _ => rfl
  | n :: l, k => by rw [forceNs, forceN_eq, forceNs_eq l]

/-- What the kernel keeps of a polynomial: the scaled coefficients, their number, `off`, `2^(s·(k - 1))` and `l1`. -/
structure Pk where
  Q : List ℤ
  k : ℕ
  o : ℕ
  K : ℕ
  l : ℕ

def mkPk (s H : ℕ) (p : List ℤ) : Pk := ⟨scl s p, p.length, off H (2 * H) p.length, 2 ^ (s * (p.length - 1)), l1 p⟩

/-- `f (mkPk s H p)`, evaluated. -/
def withPk {α : Type} (s H : ℕ) (p : List ℤ) (f : Pk → α) : α :=
  force (scl s p) fun Q => forceN p.length fun k => forceN (off H (2 * H) k) fun o => forceN (2 ^ (s * (k - 1))) fun K =>
    forceN (l1 p) fun l => f ⟨Q, k, o, K, l⟩

theorem withPk_eq {α : Type} (s H : ℕ) (p : List ℤ) (f : Pk → α) : withPk s H p f = f (mkPk s H p) := by
  simp only [withPk, force_eq, forceN_eq]; rfl

/-- Whether `|p - c| ≤ E` on `[(u - v)/2^s, (u + v)/2^s]`, `m = u + v·2H`. -/
def supK (H : ℕ) (m : ℤ) (p : Pk) (c : ℤ) (E : ℕ) : Bool :=
  evF m p.Q fun V => forceN (Int.toNat (V + Int.ofNat p.o - Int.mul c (Int.ofNat p.K))) fun W =>
    decide (0 < p.k) && decide (dl1 H (2 * H) p.k W ≤ E * p.K) && decide ((p.l + c.natAbs) * p.K < H)

theorem supK_spec {s H u v : ℕ} (hv : 0 < v) (huv : u + v ≤ 2 ^ s) {p : List ℤ} {c : ℤ} {E : ℕ}
    (h : supK H (u + v * (2 * H : ℕ)) (mkPk s H p) c E = true) {t : ℝ} (h1 : ((u : ℝ) - v) / 2 ^ s ≤ t) (h2 : t ≤ ((u : ℝ) + v) / 2 ^ s) :
    |ev p t - c| ≤ E := by
  obtain ⟨a, p, rfl⟩ : ∃ a p', p = a :: p' := by
    cases p with
    | nil => simp [supK, evF_eq, mkPk] at h
    | cons a p => exact ⟨a, p, rfl⟩
  simp only [supK, evF_eq, forceN_eq, mkPk, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, Nat.add_sub_cancel] at h
  obtain ⟨⟨-, h⟩, hl⟩ := h
  -- `p - c`
  set p' := (a - c) :: p with hp'
  have S0 : 0 < 2 ^ s := Nat.two_pow_pos s
  have l' : l1 p' ≤ l1 (a :: p) + c.natAbs := by
    have := Int.natAbs_sub_le a c
    change (a - c).natAbs + l1 p ≤ a.natAbs + l1 p + c.natAbs; omega
  have hq : l1 (comp s u v p') < H := by
    have := l1_comp (s := s) (u := u) (v := v) (by simpa using huv) p'
    rw [hp', List.length_cons, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (s * p.length)), Nat.mul_assoc] at this
    have := Nat.le_of_mul_le_mul_left this S0
    refine (this.trans ?_).trans_lt hl
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ l'
  have eV : evI (u + v * (2 * H : ℕ)) (scl s (a :: p)) - c * (2 ^ (s * p.length) : ℕ) = evI ((2 * H : ℕ) : ℤ) (comp s u v p') := by
    rw [← evI_scl, hp', scl, scl, evI, evI]
    change a * ((2 ^ (s * p.length) : ℕ) : ℤ) + _ - _ = (a - c) * ((2 ^ (s * p.length) : ℕ) : ℤ) + _
    ring
  have len : (comp s u v p').length = p.length + 1 := by rw [comp_length, hp', List.length_cons]
  -- the digits
  have nn : ∀ q : List ℤ, l1 q < H → 0 ≤ evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length := by
    intro q
    induction q with
    | nil => intro _; simp [evI, off]
    | cons b q ih =>
      intro hb
      have hb : b.natAbs + l1 q < H := hb
      have := ih (by omega)
      rw [evI, List.length_cons, off, forceN_eq,
        show b + ((2 * H : ℕ) : ℤ) * evI ((2 * H : ℕ) : ℤ) q + ((H + 2 * H * off H (2 * H) q.length : ℕ) : ℤ) =
          (b + H) + (2 * H : ℕ) * (evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length) by push_cast; ring]
      have : 0 ≤ b + H := by omega
      positivity
  have n0 := nn _ hq
  have d := dl1_eq (comp s u v p') _ hq (Int.toNat_of_nonneg n0)
  have eW : evI (u + v * (2 * H : ℕ)) (scl s (a :: p)) + Int.ofNat (off H (2 * H) (p.length + 1)) -
      Int.mul c (Int.ofNat (2 ^ (s * p.length))) = evI ((2 * H : ℕ) : ℤ) (comp s u v p') + off H (2 * H) (comp s u v p').length := by
    rw [← eV, len]
    change _ + ((off H (2 * H) (p.length + 1) : ℕ) : ℤ) - c * ((2 ^ (s * p.length) : ℕ) : ℤ) = _
    ring
  rw [eW, ← len, d] at h
  -- the bound
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  rw [div_le_iff₀ hs] at h1
  rw [le_div_iff₀ hs] at h2
  have hx : |(t * 2 ^ s - u) / v| ≤ 1 := by
    rw [abs_div, abs_of_pos v0, div_le_one v0, abs_le]
    constructor <;> linarith only [h1, h2]
  have k := ev_le_l1 (comp s u v p') hx
  have e := ev_comp s u v ((t * 2 ^ s - u) / v) p'
  have ht : (((u : ℤ) : ℝ) + ((v : ℤ) : ℝ) * ((t * 2 ^ s - u) / v)) / 2 ^ s = t := by push_cast; field_simp; ring
  rw [ht, hp', List.length_cons, mul_add, pow_add, mul_one, mul_comm ((2 : ℝ) ^ (s * p.length)), mul_assoc, ← hp'] at e
  have e' := mul_left_cancel₀ hs.ne' e
  have e2 : ev p' t = ev (a :: p) t - c := by rw [hp', ev, ev]; push_cast; ring
  rw [e', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (s * p.length)), e2] at k
  have h' : ((l1 (comp s u v p') : ℕ) : ℝ) ≤ E * 2 ^ (s * p.length) := by exact_mod_cast h
  refine le_of_mul_le_mul_left (k.trans (h'.trans (le_of_eq (mul_comm _ _)))) (by positivity)

end Mathri.Special.BesselN.F32
