/-
`|f| ≤ K` on boxes for a polynomial `f` in two variables with integer coefficients, for the kernel (`packT`): the coefficients of `f` around the middle
of the box are the digits of one integer, as in `Mathri.Special.BesselN.F32.supK`, so that Horner's rule is a multiplication a step in each variable; then
the sum of the magnitudes of the digits. Of the powers of the second variable only the first `q` are kept: on a narrow strip the others are small (`tail_l1`).
-/
module

public import Mathri.Special.BesselN.TransRes
public import Mathri.Special.BesselN.F32.RowsPack
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly Mathri.Special.BesselN.F32

/-- `f((u + v·a)/2^s)·2^(s(k - 1))`, `k` the number of the rows. -/
def cM (s : ℕ) (u v : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: M => adM [smul (2 ^ (s * M.length) : ℕ) r] (adM (smM u (cM s u v M)) ([] :: smM v (cM s u v M)))

theorem cM_ev (s : ℕ) (u v : ℤ) (a b : ℝ) : ∀ M : List (List ℤ), 2 ^ s * ev2 a b (cM s u v M) = 2 ^ (s * M.length) * ev2 ((u + v * a) / 2 ^ s) b M
  | [] => by simp [cM, ev2]
  | r :: M => by
    have ih := cM_ev s u v a b M
    rw [cM, adM_ev, adM_ev, ev2, ev2, ev2, smL_ev, smM_ev, smM_ev, ev1, ev2, List.length_cons, Nat.mul_succ, pow_add]
    push_cast
    generalize ev2 ((u + v * a) / 2 ^ s) b M = E at *
    generalize ev2 a b (cM s u v M) = F at *
    field_simp
    linear_combination (u + v * a) * ih

def l1M : List (List ℤ) → ℕ
  | [] => 0
  | r :: M => Nat.add (l1 r) (l1M M)

private theorem l1_add' : ∀ p q : List ℤ, l1 (add p q) ≤ l1 p + l1 q
  | [], q => by simp [add, l1]
  | a :: p, [] => by simp [add, l1]
  | a :: p, b :: q => by
    have h := l1_add' p q
    have h' := Int.natAbs_add_le a b
    simp only [add, l1, Nat.add_eq, Int.add_def] at h h' ⊢; omega

private theorem l1_smul' (c : ℤ) : ∀ p : List ℤ, l1 (smul c p) = c.natAbs * l1 p
  | [] => by simp [smul, l1]
  | a :: p => by
    have h := l1_smul' c p
    simp only [smul, List.map_cons, l1, Nat.add_eq] at h ⊢
    rw [h, Int.natAbs_mul, Nat.mul_add]

private theorem l1M_ad : ∀ M N : List (List ℤ), l1M (adM M N) ≤ l1M M + l1M N
  | [], N => by simp [adM, l1M]
  | r :: M, [] => by simp [adM, l1M]
  | r :: M, t :: N => by
    have h := l1M_ad M N
    have h' := l1_add' r t
    simp only [adM, l1M, Nat.add_eq] at h ⊢; omega

private theorem l1M_sm (c : ℤ) : ∀ M : List (List ℤ), l1M (smM c M) = c.natAbs * l1M M
  | [] => rfl
  | r :: M => by
    have h := l1M_sm c M
    simp only [smM, List.map_cons, l1M, Nat.add_eq] at h ⊢
    rw [h, l1_smul', Nat.mul_add]

private theorem cM_l1 {s : ℕ} {u v : ℤ} (h : u.natAbs + v.natAbs ≤ 2 ^ s) : ∀ M : List (List ℤ), 2 ^ s * l1M (cM s u v M) ≤ 2 ^ (s * M.length) * l1M M
  | [] => by simp [cM, l1M]
  | r :: M => by
    have ih := cM_l1 h M
    have h1 : l1M (cM s u v (r :: M)) ≤ 2 ^ (s * M.length) * l1 r + (u.natAbs + v.natAbs) * l1M (cM s u v M) := by
      rw [cM]
      refine (l1M_ad _ _).trans (Nat.add_le_add (le_of_eq ?_) ((l1M_ad _ _).trans (le_of_eq ?_)))
      · change l1 (smul _ r) + 0 = _
        rw [l1_smul', Int.natAbs_natCast, Nat.add_zero]
      · change _ + (0 + l1M _) = _
        rw [l1M_sm, l1M_sm, Nat.zero_add, Nat.add_mul]
    have h2 : (u.natAbs + v.natAbs) * l1M (cM s u v M) ≤ 2 ^ (s * M.length) * l1M M := (Nat.mul_le_mul_right _ h).trans ih
    change _ ≤ _ * (l1 r + l1M M)
    rw [List.length_cons, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (s * M.length)), Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (h1.trans ?_)
    rw [Nat.mul_add]; exact Nat.add_le_add_left h2 _

private theorem add_len : ∀ p q : List ℤ, (add p q).length = max p.length q.length
  | [], q => by simp [add]
  | a :: p, [] => by simp [add]
  | a :: p, b :: q => by simp only [add, List.length_cons, add_len p q]; omega

private theorem ad_le {m : ℕ} : ∀ M N : List (List ℤ), (∀ r ∈ M, r.length ≤ m) → (∀ r ∈ N, r.length ≤ m) → ∀ r ∈ adM M N, r.length ≤ m
  | [], _, _, h => h
  | _ :: _, [], h, _ => h
  | r :: M, t :: N, h, h' => by
    intro q hq
    rw [adM, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rw [add_len]; exact max_le (h r List.mem_cons_self) (h' t List.mem_cons_self)
    · exact ad_le M N (fun r hr => h r (List.mem_cons_of_mem _ hr)) (fun r hr => h' r (List.mem_cons_of_mem _ hr)) q hq

private theorem ad_len : ∀ M N : List (List ℤ), (adM M N).length = max M.length N.length
  | [], q => by simp [adM]
  | a :: p, [] => by simp [adM]
  | a :: p, b :: q => by simp only [adM, List.length_cons, ad_len p q]; omega

private theorem sm_le {m : ℕ} (c : ℤ) {M : List (List ℤ)} (h : ∀ r ∈ M, r.length ≤ m) : ∀ r ∈ smM c M, r.length ≤ m := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  rw [smul, List.length_map]; exact h t ht

private theorem cM_shape {m s : ℕ} {u v : ℤ} : ∀ M : List (List ℤ), (∀ r ∈ M, r.length ≤ m) → (cM s u v M).length = M.length ∧ ∀ r ∈ cM s u v M, r.length ≤ m
  | [], _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | r :: M, h => by
    obtain ⟨a, b⟩ := cM_shape (s := s) (u := u) (v := v) M fun r hr => h r (List.mem_cons_of_mem _ hr)
    constructor
    · simp only [cM, ad_len, smM, List.length_map, List.length_cons, a, List.length_nil]; omega
    · refine ad_le _ _ (fun t ht => ?_) (ad_le _ _ (sm_le _ b) fun t ht => ?_)
      · rw [List.mem_singleton] at ht; subst ht; rw [smul, List.length_map]; exact h r List.mem_cons_self
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact Nat.zero_le _
        · exact sm_le _ b t ht

/-- `f(Y, X)`. -/
def evP (X Y : ℤ) : List (List ℤ) → ℤ
  | [] => 0
  | r :: M => evI X r + Y * evP X Y M

private theorem evI_add (X : ℤ) : ∀ p q : List ℤ, evI X (add p q) = evI X p + evI X q
  | [], q => by simp [add, evI]
  | a :: p, [] => by simp [add, evI]
  | a :: p, b :: q => by rw [add, evI, evI, evI, evI_add X p q, Int.add_def]; ring

private theorem evI_smul (c X : ℤ) : ∀ p : List ℤ, evI X (smul c p) = c * evI X p
  | [] => by simp [smul, evI]
  | a :: p => by
    have := evI_smul c X p
    rw [smul] at this ⊢
    rw [List.map_cons, evI, evI, this]; ring

private theorem evP_ad (X Y : ℤ) : ∀ M N : List (List ℤ), evP X Y (adM M N) = evP X Y M + evP X Y N
  | [], N => by simp [adM, evP]
  | r :: M, [] => by simp [adM, evP]
  | r :: M, t :: N => by rw [adM, evP, evP, evP, evP_ad X Y M N, evI_add]; ring

private theorem evP_sm (c X Y : ℤ) : ∀ M : List (List ℤ), evP X Y (smM c M) = c * evP X Y M
  | [] => by simp [smM, evP]
  | r :: M => by
    have := evP_sm c X Y M
    rw [smM] at this ⊢
    rw [List.map_cons, evP, evP, this, evI_smul]; ring

/-- The packed value of `cM` by Horner's rule on the packed rows. -/
private theorem cM_pack (s : ℕ) (u v X Y : ℤ) : ∀ M : List (List ℤ), evP X Y (cM s u v M) = evI (u + v * Y) (scl s (M.map (evI X)))
  | [] => rfl
  | r :: M => by
    rw [cM, evP_ad, evP_ad, evP, evP, evP, evI_smul, evP_sm, evP_sm, cM_pack s u v X Y M, List.map_cons, scl, evI, evI, List.length_map,
      show Int.mul (evI X r) (Int.ofNat (Nat.pow 2 (Nat.mul s M.length))) = evI X r * ((2 ^ (s * M.length) : ℕ) : ℤ) from rfl]
    ring

private theorem evI_pad (X : ℤ) (m : ℕ) (q : List ℤ) : ∀ r : List ℤ, evI X (r ++ List.replicate m 0 ++ q) = evI X r + X ^ (r.length + m) * evI X q
  | [] => by
    induction m with
    | zero => simp [evI]
    | succ m ih =>
      rw [List.nil_append] at ih ⊢
      rw [List.replicate_succ, List.cons_append]
      refine (congrArg (0 + X * ·) ih).trans ?_
      simp only [evI, List.length_nil, Nat.zero_add, pow_succ]; ring
  | c :: r => by rw [List.cons_append, List.cons_append, evI, evI, evI_pad X m q r, List.length_cons]; ring

private theorem l1_app : ∀ p q : List ℤ, l1 (p ++ q) = l1 p + l1 q
  | [], q => by simp [l1]
  | a :: p, q => by rw [List.cons_append, l1, l1, l1_app p q]; simp only [Nat.add_eq]; omega

private theorem l1_zeros : ∀ m : ℕ, l1 (List.replicate m 0) = 0
  | 0 => rfl
  | m + 1 => by rw [List.replicate_succ, l1, l1_zeros m]; rfl

/-- All the digits. -/
private def flat (m : ℕ) : List (List ℤ) → List ℤ
  | [] => []
  | r :: M => padL m r ++ flat m M

private theorem flat_all (X : ℤ) (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length ≤ m) →
    evI X (flat m M) = evP X (X ^ m) M ∧ (flat m M).length = m * M.length ∧ l1 (flat m M) = l1M M
  | [], _ => ⟨rfl, rfl, rfl⟩
  | r :: M, h => by
    obtain ⟨a, b, c⟩ := flat_all X m M fun r hr => h r (List.mem_cons_of_mem _ hr)
    have l := h r List.mem_cons_self
    refine ⟨?_, ?_, ?_⟩
    · rw [flat, padL, evI_pad, a, evP, Nat.add_sub_cancel' l]
    · rw [flat, List.length_append, b, padL, List.length_append, List.length_replicate, List.length_cons, Nat.mul_succ]; omega
    · rw [flat, l1_app, c, padL, l1_app, l1_zeros]; rfl

private theorem off_nn {H : ℕ} : ∀ q : List ℤ, l1 q < H → 0 ≤ evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length
  | [], _ => by simp [evI, off]
  | b :: q, hb => by
    have hb : b.natAbs + l1 q < H := hb
    have := off_nn q (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hb)
    rw [evI, List.length_cons, off, forceN_eq,
      show b + ((2 * H : ℕ) : ℤ) * evI ((2 * H : ℕ) : ℤ) q + ((H + 2 * H * off H (2 * H) q.length : ℕ) : ℤ) =
        (b + H) + (2 * H : ℕ) * (evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length) by push_cast; ring]
    have : 0 ≤ b + H := by omega
    positivity

/-- The rows at `u + v·X`. -/
def packR {α : Type} (s : ℕ) (m : ℤ) : List (List ℤ) → (List ℤ → α) → α
  | [], k => k []
  | r :: M, k => force (scl s r) fun q => evF m q fun z => packR s m M fun l => k (z :: l)

theorem packR_eq {α : Type} (s : ℕ) (m : ℤ) : ∀ (M : List (List ℤ)) (k : List ℤ → α), packR s m M k = k (M.map fun r => evI m (scl s r))
  | [], _ => rfl
  | r :: M, k => by rw [packR, force_eq, evF_eq, packR_eq s m M]; rfl

/-- `dl1` of `k` rows of `m` digits, `Y = X^m`: a row is cut off first. -/
def dl2 (H X Y m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, W => forceN (Nat.mod W Y) fun r => forceN (Nat.div W Y) fun W => forceN (dl1 H X m r) fun d => Nat.add d (dl2 H X Y m k W)

private theorem dl1_app {H X : ℕ} (n : ℕ) : ∀ (m W : ℕ), dl1 H X (m + n) W = dl1 H X m (W % X ^ m) + dl1 H X n (W / X ^ m)
  | 0, W => by simp [dl1]
  | m + 1, W => by
    have ih := dl1_app (H := H) (X := X) n m (W / X)
    rw [Nat.succ_add, dl1, dl1]
    simp only [forceN_eq]
    have e1 : (W % X ^ (m + 1)).mod X = W.mod X := Nat.mod_mod_of_dvd _ (Dvd.intro_left _ rfl)
    have e2 : (W % X ^ (m + 1)).div X = W / X % X ^ m := by
      rw [pow_succ, Nat.mul_comm]; exact Nat.mod_mul_right_div_self _ _ _
    rw [e1, e2, show W.div X = W / X from rfl, ih, Nat.div_div_eq_div_mul, ← pow_succ']
    simp only [Nat.add_eq]; omega

theorem dl2_eq (H X m : ℕ) : ∀ k W : ℕ, dl2 H X (X ^ m) m k W = dl1 H X (m * k) W
  | 0, _ => rfl
  | k + 1, W => by
    rw [dl2, forceN_eq, forceN_eq, forceN_eq, dl2_eq H X m k, Nat.mul_succ, Nat.add_comm (m * k), dl1_app]; rfl

/-! ## The powers from `q` on -/

/-- `Σ λ^(i + n)·cᵢ·xⁱ`. -/
private def pwL (c : ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | n, a :: p => a * c ^ n :: pwL c (n + 1) p

private theorem pwL_add (c : ℤ) : ∀ (p q : List ℤ) (n : ℕ), pwL c n (add p q) = add (pwL c n p) (pwL c n q)
  | [], q, n => by simp [add, pwL]
  | a :: p, [], n => by simp [add, pwL]
  | a :: p, b :: q, n => by
    rw [add, pwL, pwL, pwL, add, pwL_add c p q]; congr 1; rw [Int.add_def, Int.add_def]; ring

private theorem pwL_smul (c d : ℤ) : ∀ (p : List ℤ) (n : ℕ), pwL c n (smul d p) = smul d (pwL c n p)
  | [], _ => rfl
  | a :: p, n => by
    have := pwL_smul c d p (n + 1)
    rw [smul] at this ⊢
    rw [List.map_cons, pwL, this, pwL, smul, smul, List.map_cons]; congr 1; ring

private theorem pwL_succ (c : ℤ) : ∀ (p : List ℤ) (n : ℕ), pwL c (n + 1) p = smul c (pwL c n p)
  | [], _ => rfl
  | a :: p, n => by
    have := pwL_succ c p (n + 1)
    rw [pwL, this, pwL, smul, smul, List.map_cons]; congr 1; ring

private theorem smul_smul' (c d : ℤ) (p : List ℤ) : smul c (smul d p) = smul (c * d) p := by
  simp only [smul, List.map_map]; exact List.map_congr_left fun x _ => (mul_assoc c d x).symm

private theorem comp_pw (s : ℕ) (u v c : ℤ) : ∀ p : List ℤ, comp s u (v * c) p = pwL c 0 (comp s u v p)
  | [] => rfl
  | a :: p => by
    have ih := comp_pw s u v c p
    rw [comp, comp, force_eq, force_eq, ih, mulLin, mulLin, pwL_add, pwL_add, pwL_smul, pwL, pwL, pwL, pwL_smul, pwL_succ, smul_smul', pow_zero, mul_one, zero_mul]

private theorem pw_l1 {c : ℕ} (hc : 0 < c) (q : ℕ) : ∀ (p : List ℤ) (n : ℕ), c ^ n * l1 p ≤ l1 (pwL c n p)
  | [], _ => by simp [l1]
  | a :: p, n => by
    have ih := pw_l1 hc q p (n + 1)
    have e : (a * (c : ℤ) ^ n).natAbs = c ^ n * a.natAbs := by rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Nat.mul_comm]
    have m : c ^ n * l1 p ≤ c ^ (n + 1) * l1 p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc n.le_succ)
    rw [pwL]; simp only [l1, Nat.add_eq]
    rw [e, Nat.mul_add]; omega

private theorem pw_drop {c : ℕ} (hc : 0 < c) : ∀ (q : ℕ) (p : List ℤ) (n : ℕ), c ^ (n + q) * l1 (p.drop q) ≤ l1 (pwL c n p)
  | 0, p, n => pw_l1 hc 0 p n
  | q + 1, [], n => by simp [l1]
  | q + 1, a :: p, n => by
    have ih := pw_drop hc q p (n + 1)
    rw [List.drop_succ_cons, pwL, show n + (q + 1) = n + 1 + q by omega]; simp only [l1, Nat.add_eq]; omega

/-- The coefficients from `q` on, on an interval `c` times shorter than one that is in `[-1, 1]` still. -/
private theorem tail_l1 {s m q c : ℕ} {u v : ℕ} (hc : 0 < c) (h : u + v * c ≤ 2 ^ s) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) →
    2 ^ s * (c ^ q * l1M (M.map fun r => (comp s u v r).drop q)) ≤ 2 ^ (s * m) * l1M M
  | [], _ => by simp [l1M]
  | r :: M, hM => by
    have ih := tail_l1 (q := q) hc h M fun r hr => hM r (List.mem_cons_of_mem _ hr)
    have c1 := l1_comp (s := s) (u := (u : ℤ)) (v := (v : ℤ) * (c : ℤ)) (by rw [Int.natAbs_mul]; simpa using h) r
    rw [hM r List.mem_cons_self, comp_pw] at c1
    have c2 := pw_drop hc q (comp s u v r) 0
    rw [Nat.zero_add] at c2
    have c3 := (Nat.mul_le_mul_left (2 ^ s) c2).trans c1
    change 2 ^ s * (c ^ q * (l1 _ + l1M _)) ≤ 2 ^ (s * m) * (l1 r + l1M M)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; exact Nat.add_le_add c3 ih

private theorem off_lt {H : ℕ} (hH : 0 < H) : ∀ q : List ℤ, l1 q < H → evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length < ((2 * H : ℕ) : ℤ) ^ q.length
  | [], _ => by simp [evI, off]
  | b :: q, hb => by
    have hb : b.natAbs + l1 q < H := hb
    have := off_lt hH q (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hb)
    rw [evI, List.length_cons, off, forceN_eq, pow_succ,
      show b + ((2 * H : ℕ) : ℤ) * evI ((2 * H : ℕ) : ℤ) q + ((H + 2 * H * off H (2 * H) q.length : ℕ) : ℤ) =
        (b + H) + (2 * H : ℕ) * (evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length) by push_cast; ring]
    generalize evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length = A at *
    generalize ((2 * H : ℕ) : ℤ) ^ q.length = P at *
    have h1 : b + H < ((2 * H : ℕ) : ℤ) := by omega
    have h2 : (0 : ℤ) ≤ ((2 * H : ℕ) : ℤ) := by positivity
    have := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt this) h2
    linarith only [this, h1]

private theorem evI_split (X : ℤ) : ∀ (q : ℕ) (r : List ℤ), q ≤ r.length → evI X r = evI X (r.take q) + X ^ q * evI X (r.drop q)
  | 0, r, _ => by simp [evI]
  | q + 1, [], h => absurd h (by simp)
  | q + 1, a :: r, h => by
    rw [List.take_succ_cons, List.drop_succ_cons, evI, evI, evI_split X q r (by simpa using h)]; ring

private theorem l1_take (q : ℕ) (r : List ℤ) : l1 (r.take q) ≤ l1 r := by
  conv_rhs => rw [← List.take_append_drop q r]
  rw [l1_app]; omega

/-- The first `q` digits. -/
def cutI (o Y z : ℤ) : ℤ := Int.sub (Int.emod (Int.add z o) Y) o

private theorem cutI_eq {H q : ℕ} (hH : 0 < H) {r : List ℤ} (hq : q ≤ r.length) (h : l1 r < H) :
    cutI (off H (2 * H) q : ℕ) (((2 * H : ℕ) : ℤ) ^ q) (evI ((2 * H : ℕ) : ℤ) r) = evI ((2 * H : ℕ) : ℤ) (r.take q) := by
  have t := (l1_take q r).trans_lt h
  have a := off_nn _ t
  have b := off_lt hH _ t
  rw [List.length_take, Nat.min_eq_left hq] at a b
  have e : (evI ((2 * H : ℕ) : ℤ) r + (off H (2 * H) q : ℕ)) % ((2 * H : ℕ) : ℤ) ^ q = evI ((2 * H : ℕ) : ℤ) (r.take q) + (off H (2 * H) q : ℕ) := by
    rw [evI_split _ q r hq, show ∀ a b c : ℤ, a + b + c = a + c + b from fun a b c => by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt a b
  change (evI ((2 * H : ℕ) : ℤ) r + (off H (2 * H) q : ℕ)) % ((2 * H : ℕ) : ℤ) ^ q - (off H (2 * H) q : ℕ) = _
  rw [e]; ring

/-- The boxes of `a` at the edges `l, e₁, …` over `2^s`; `ρ` the rows, scaled, `o` the offset of the `m·k` digits, `B` the bound. -/
def boxes (H m k : ℕ) (Y : ℤ) (ρ : List ℤ) (o B top : ℕ) : ℕ → List ℕ → Bool
  | l, [] => Nat.beq l top
  | l, e :: E => Nat.blt l e && Nat.ble e top &&
      (evF (Int.add (Int.ofNat (l + e)) (Int.mul (Int.ofNat (e - l)) Y)) ρ fun V => forceN (Int.toNat (Int.add V (Int.ofNat o))) fun W =>
        forceN (2 * H) fun X => forceN (Int.toNat Y) fun y => Nat.ble (dl2 H X y m k W) B) && boxes H m k Y ρ o B top e E

/-- `|f| ≤ K` for `a` in `[l, h]/2^s`, in boxes at the edges `E`, and `b` in `[l₂, h₂]/2^s`: the rows have the length `m`, the digits are below `2^t`;
`q` powers of `b`, all of them or the others at most 1 as the strip is `c` times shorter than one in `[-1, 1]`. -/
def packT (s t m q c : ℕ) (M : List (List ℤ)) (K l h : ℕ) (E : List ℕ) (l₂ h₂ : ℕ) : Bool :=
  forceN (2 ^ t) fun H => forceZ (Int.ofNat (2 * H)) fun X => forceZ (Int.pow X q) fun Y => forceN (s + 1) fun s' => forceN M.length fun k =>
    forceN (2 ^ (s' * (m - 1) + s' * (k - 1))) fun F => forceN (off H (2 * H) (q * k)) fun o => forceN ((K - 1) * F) fun B => forceN (l1M M) fun L =>
      M.all (fun r => Nat.beq r.length m) && Nat.blt 0 m && Nat.blt 0 k && Nat.blt l₂ h₂ && Nat.ble h₂ (2 ^ s) && Nat.ble h (2 ^ s) && Nat.blt l h &&
        Nat.blt (L * F) H && Nat.ble q m && Nat.blt 0 c && Nat.ble (l₂ + h₂ + (h₂ - l₂) * c) (2 ^ s') && (Nat.beq q m || Nat.ble L (c ^ q)) && Nat.blt 0 K &&
        forceZ (Int.add (Int.ofNat (l₂ + h₂)) (Int.mul (Int.ofNat (h₂ - l₂)) X)) fun x => forceZ (Int.ofNat (off H (2 * H) q)) fun o' =>
          packR s' x M fun ρ => force (ρ.map (cutI o' Y)) fun ρ => force (scl s' ρ) fun ρ => boxes H q k Y ρ o B h l E

private theorem mid_le {s l h : ℕ} (hl : l < h) {a : ℝ} (h1 : (l : ℝ) ≤ 2 ^ s * a) (h2 : 2 ^ s * a ≤ h) :
    ∃ z : ℝ, |z| ≤ 1 ∧ (((l + h : ℕ) : ℤ) + ((h - l : ℕ) : ℤ) * z) / 2 ^ (s + 1) = a := by
  have d : (0 : ℝ) < (h : ℝ) - l := sub_pos.2 (by exact_mod_cast hl)
  refine ⟨(2 * (2 ^ s * a) - (l + h)) / (h - l), ?_, ?_⟩
  · rw [abs_div, abs_of_pos d, div_le_one d, abs_le]; constructor <;> linarith only [h1, h2]
  · push_cast [Nat.cast_sub hl.le]; field_simp; ring

private theorem ev2_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : ∀ M : List (List ℤ), |ev2 a b M| ≤ l1M M
  | [] => by simp [ev2, l1M]
  | r :: M => by
    have e : ∀ r : List ℤ, ev1 b r = ev r b := fun r => by
      induction r with
      | nil => rfl
      | cons c r ih => rw [ev1, ev, ih]
    have h := ev2_le ha hb M
    have h' := ev_le_l1 r hb
    rw [← e] at h'
    rw [ev2, l1M, show Nat.add (l1 r) (l1M M) = l1 r + l1M M from rfl]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_of_le_one_left (abs_nonneg (ev2 a b M)) ha
    push_cast; linarith only [h, h', this]

private theorem comp_ev2 (s : ℕ) (u v : ℤ) (a b : ℝ) (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) →
    2 ^ s * ev2 a b (M.map (comp s u v)) = 2 ^ (s * m) * ev2 a ((u + v * b) / 2 ^ s) M
  | [], _ => by simp [ev2]
  | r :: M, h => by
    have ih := comp_ev2 s u v a b m M fun r hr => h r (List.mem_cons_of_mem _ hr)
    have e : ∀ (b : ℝ) (r : List ℤ), ev1 b r = ev r b := fun b r => by
      induction r with
      | nil => rfl
      | cons c r ih => rw [ev1, ev, ih]
    have c := ev_comp s u v b r
    rw [h r List.mem_cons_self] at c
    rw [List.map_cons, ev2, ev2, e, e]
    linear_combination c + a * ih

private theorem comp_l1 {s m : ℕ} {u v : ℤ} (hu : u.natAbs + v.natAbs ≤ 2 ^ s) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) →
    2 ^ s * l1M (M.map (comp s u v)) ≤ 2 ^ (s * m) * l1M M
  | [], _ => by simp [l1M]
  | r :: M, h => by
    have ih := comp_l1 hu M fun r hr => h r (List.mem_cons_of_mem _ hr)
    have c := l1_comp hu r
    rw [h r List.mem_cons_self] at c
    change 2 ^ s * (l1 _ + l1M _) ≤ 2 ^ (s * m) * (l1 r + l1M M)
    rw [Nat.mul_add, Nat.mul_add]; exact Nat.add_le_add c ih

/-- One box, for rows of at most `m` coefficients. -/
private theorem box_ok {S H m : ℕ} {N : List (List ℤ)} (hN : ∀ r ∈ N, r.length ≤ m) (hk : 0 < N.length) {B : ℕ} {u v : ℤ}
    (hu : u.natAbs + v.natAbs ≤ 2 ^ S) (hH : l1M N * 2 ^ (S * (N.length - 1)) < H)
    (h : dl1 H (2 * H) (m * N.length) (Int.toNat (evI (u + v * ((2 * H : ℕ) : ℤ) ^ m) (scl S (N.map (evI ((2 * H : ℕ) : ℤ)))) +
      (off H (2 * H) (m * N.length) : ℕ))) ≤ B) {z y : ℝ} (hz : |z| ≤ 1) (hy : |y| ≤ 1) :
    |ev2 ((u + v * z) / 2 ^ S) y N| * 2 ^ (S * (N.length - 1)) ≤ B := by
  set M₂ := cM S u v N with h₂
  obtain ⟨L₂, R₂⟩ := cM_shape (s := S) (u := u) (v := v) N hN
  rw [← h₂] at L₂ R₂
  obtain ⟨f1, f2, f3⟩ := flat_all ((2 * H : ℕ) : ℤ) m M₂ R₂
  have p0 : 0 < 2 ^ S := Nat.two_pow_pos _
  have e2 : S * N.length = S * (N.length - 1) + S := by rw [← Nat.mul_succ]; congr 1; omega
  have q2 := cM_l1 hu N
  rw [← h₂, e2, pow_add] at q2
  have q2 : l1M M₂ ≤ 2 ^ (S * (N.length - 1)) * l1M N := Nat.le_of_mul_le_mul_left (q2.trans (le_of_eq (by ring))) p0
  have q : l1M M₂ < H := q2.trans_lt (lt_of_eq_of_lt (Nat.mul_comm _ _) hH)
  have fl : m * N.length = (flat m M₂).length := by rw [f2, L₂]
  rw [← cM_pack, ← h₂, ← f1, fl] at h
  have d := dl1_eq (flat m M₂) _ (by rw [f3]; exact q) (Int.toNat_of_nonneg (off_nn _ (by rw [f3]; exact q)))
  rw [d, f3] at h
  have c2 := cM_ev S u v z y N
  rw [← h₂, e2, pow_add] at c2
  have P : (0 : ℝ) < 2 ^ S := by positivity
  have c2 : ev2 z y M₂ = 2 ^ (S * (N.length - 1)) * ev2 ((u + v * z) / 2 ^ S) y N := mul_left_cancel₀ P.ne' (by rw [c2]; ring)
  have g := (ev2_le hz hy M₂).trans ((Nat.cast_le (α := ℝ)).2 h)
  rwa [c2, abs_mul, abs_of_pos (by positivity), mul_comm] at g

private theorem ev2_take (a y : ℝ) (q : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, q ≤ r.length) →
    ev2 a y M = ev2 a y (M.map (·.take q)) + y ^ q * ev2 a y (M.map (·.drop q))
  | [], _ => by simp [ev2]
  | r :: M, h => by
    have sp : ∀ (q : ℕ) (r : List ℤ), ev1 y r = ev1 y (r.take q) + y ^ q * ev1 y (r.drop q) := fun q => by
      induction q with
      | zero => intro r; simp [ev1]
      | succ q ih => intro r; cases r with
        | nil => simp [ev1]
        | cons a r => rw [List.take_succ_cons, List.drop_succ_cons, ev1, ev1, ih r]; ring
    rw [List.map_cons, List.map_cons, ev2, ev2, ev2, ev2_take a y q M (fun r hr => h r (List.mem_cons_of_mem _ hr)), sp q r]; ring

private theorem l1M_take (q : ℕ) : ∀ M : List (List ℤ), l1M (M.map (·.take q)) ≤ l1M M
  | [] => le_rfl
  | r :: M => Nat.add_le_add (l1_take q r) (l1M_take q M)

private theorem l1_mem : ∀ {M : List (List ℤ)} {r : List ℤ}, r ∈ M → l1 r ≤ l1M M
  | t :: M, r, h => by
    rw [l1M, show Nat.add (l1 t) (l1M M) = l1 t + l1M M from rfl]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := l1_mem h; omega

/-- **`|f| ≤ K` on the strip.** -/
theorem packT_spec {s t m q c : ℕ} {M : List (List ℤ)} {K l h : ℕ} {E : List ℕ} {l₂ h₂ : ℕ} (H : packT s t m q c M K l h E l₂ h₂ = true) {a b : ℝ}
    (a0 : (l : ℝ) ≤ 2 ^ s * a) (a1 : 2 ^ s * a ≤ h) (b0 : (l₂ : ℝ) ≤ 2 ^ s * b) (b1 : 2 ^ s * b ≤ h₂) : |ev2 a b M| ≤ K := by
  simp only [packT, forceN_eq, forceZ_eq, force_eq, packR_eq, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, HB⟩ := H
  have h1 : 0 < m := by simpa using h1
  have h2 : 0 < M.length := by simpa using h2
  have h3 : l₂ < h₂ := by simpa using h3
  have h4 : h₂ ≤ 2 ^ s := by simpa using h4
  have h5 : h ≤ 2 ^ s := by simpa using h5
  have h6 : l < h := by simpa using h6
  have h7 : l1M M * 2 ^ ((s + 1) * (m - 1) + (s + 1) * (M.length - 1)) < 2 ^ t := by simpa using h7
  have h8 : q ≤ m := Nat.le_of_ble_eq_true h8
  have h9 : 0 < c := by simpa using h9
  have h10 := Nat.le_of_ble_eq_true h10
  have h11 : q = m ∨ l1M M ≤ c ^ q := (Bool.or_eq_true _ _ ▸ h11).imp Nat.eq_of_beq_eq_true Nat.le_of_ble_eq_true
  have h12 : 0 < K := by simpa using h12
  have H0 : 0 < 2 ^ t := Nat.two_pow_pos _
  obtain ⟨y, y1, y2⟩ := mid_le h3 b0 b1
  have sz : ∀ {l h : ℕ}, l < h → h ≤ 2 ^ s → ((l + h : ℕ) : ℤ).natAbs + ((h - l : ℕ) : ℤ).natAbs ≤ 2 ^ (s + 1) := fun a b => by
    rw [Int.natAbs_natCast, Int.natAbs_natCast, pow_succ]; omega
  have hN := sz h3 h4
  have hmid := fun {l e : ℕ} (hl : l < e) (x0 : (l : ℝ) ≤ 2 ^ s * a) (x1 : 2 ^ s * a ≤ e) => mid_le hl x0 x1
  generalize s + 1 = S at *
  generalize 2 ^ t = H at *
  set M₁ := M.map (comp S ((l₂ + h₂ : ℕ) : ℤ) ((h₂ - l₂ : ℕ) : ℤ)) with h₁
  set N := M₁.map (·.take q) with h₂'
  have p0 : 0 < 2 ^ S := Nat.two_pow_pos _
  have e1 : S * m = S * (m - 1) + S := by rw [← Nat.mul_succ]; congr 1; omega
  have q1 := comp_l1 hN M hM
  rw [← h₁, e1, pow_add] at q1
  have q1 : l1M M₁ ≤ 2 ^ (S * (m - 1)) * l1M M := Nat.le_of_mul_le_mul_left (q1.trans (le_of_eq (by ring))) p0
  have q2 : l1M M₁ * 2 ^ (S * (M.length - 1)) < H := by
    refine (Nat.mul_le_mul_right _ q1).trans_lt (lt_of_eq_of_lt ?_ h7)
    rw [pow_add]; ring
  have LN : N.length = M.length := by rw [h₂', List.length_map, h₁, List.length_map]
  have R₁ : ∀ r ∈ M₁, r.length = m := fun r hr => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    rw [comp_length, hM t ht]
  have RN : ∀ r ∈ N, r.length ≤ q := fun r hr => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hr
    exact List.length_take_le _ _
  have qN : l1M N * 2 ^ (S * (N.length - 1)) < H := by rw [LN]; exact (Nat.mul_le_mul_right _ (l1M_take q M₁)).trans_lt q2
  have pk : (M.map fun r => evI (Int.add (Int.ofNat (l₂ + h₂)) (Int.mul (Int.ofNat (h₂ - l₂)) (Int.ofNat (2 * H)))) (scl S r)).map
      (cutI (Int.ofNat (off H (2 * H) q)) (Int.pow (Int.ofNat (2 * H)) q)) = N.map (evI ((2 * H : ℕ) : ℤ)) := by
    rw [h₂', h₁, List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have hr' : comp S ((l₂ + h₂ : ℕ) : ℤ) ((h₂ - l₂ : ℕ) : ℤ) r ∈ M₁ := List.mem_map_of_mem hr
    have lt : l1 (comp S ((l₂ + h₂ : ℕ) : ℤ) ((h₂ - l₂ : ℕ) : ℤ) r) < H :=
      (l1_mem hr').trans_lt ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans_lt q2)
    refine Eq.trans ?_ (cutI_eq H0 (by rw [R₁ _ hr']; exact h8) lt)
    exact congrArg (cutI _ _) (evI_scl _ _ _ _ _)
  rw [pk] at HB
  -- the powers left out
  have tl := tail_l1 (s := S) (q := q) (u := l₂ + h₂) (v := h₂ - l₂) h9 h10 M hM
  have T : l1M (M₁.map (·.drop q)) ≤ 2 ^ (S * (m - 1)) := by
    rcases h11 with h11 | h11
    · have z : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) → l1M (M.map (·.drop q)) = 0 := fun M => by
        induction M with
        | nil => exact fun _ => rfl
        | cons r M ih =>
          intro h
          rw [List.map_cons, List.drop_eq_nil_of_le (by rw [h11, h r List.mem_cons_self]), l1M, ih fun r hr => h r (List.mem_cons_of_mem _ hr)]; rfl
      rw [z M₁ R₁]; exact Nat.zero_le _
    rw [h₁, List.map_map]
    rw [e1, pow_add] at tl
    have tl : c ^ q * l1M (M.map fun r => (comp S ((l₂ + h₂ : ℕ) : ℤ) ((h₂ - l₂ : ℕ) : ℤ) r).drop q) ≤ 2 ^ (S * (m - 1)) * c ^ q :=
      (Nat.le_of_mul_le_mul_left (tl.trans (le_of_eq (by ring))) p0).trans (Nat.mul_le_mul_left _ h11)
    rw [Nat.mul_comm (2 ^ _)] at tl
    exact Nat.le_of_mul_le_mul_left tl (pow_pos h9 q)
  have a01 : |a| ≤ 1 := by
    have s0 : (0 : ℝ) < 2 ^ s := by positivity
    have h5' : (h : ℝ) ≤ 2 ^ s := by exact_mod_cast h5
    rw [abs_le]; constructor
    · have : (0 : ℝ) ≤ 2 ^ s * a := (Nat.cast_nonneg l).trans a0
      have := nonneg_of_mul_nonneg_right this s0
      linarith only [this]
    · exact le_of_mul_le_mul_left ((a1.trans h5').trans (mul_one _).ge) s0
  have P : (0 : ℝ) < 2 ^ S := by positivity
  have c1 := comp_ev2 S ((l₂ + h₂ : ℕ) : ℤ) ((h₂ - l₂ : ℕ) : ℤ) a y m M hM
  rw [y2, ← h₁, e1, pow_add] at c1
  have c1 : ev2 a y M₁ = 2 ^ (S * (m - 1)) * ev2 a b M := mul_left_cancel₀ P.ne' (by rw [c1]; ring)
  rw [ev2_take a y q M₁ (fun r hr => by rw [R₁ r hr]; exact h8), ← h₂'] at c1
  have fin : |ev2 a y N| * 2 ^ (S * (M.length - 1)) ≤ ((K - 1) * 2 ^ (S * (m - 1) + S * (M.length - 1)) : ℕ) → |ev2 a b M| ≤ K := by
    intro g
    rw [pow_add, ← mul_assoc, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h12] at g
    push_cast at g
    have g := le_of_mul_le_mul_right g (by positivity : (0 : ℝ) < 2 ^ (S * (M.length - 1)))
    have w := (ev2_le a01 y1 (M₁.map (·.drop q))).trans ((Nat.cast_le (α := ℝ)).2 T)
    have w : |y ^ q * ev2 a y (M₁.map (·.drop q))| ≤ 2 ^ (S * (m - 1)) := by
      rw [abs_mul, abs_pow]
      refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) y1)).trans (w.trans (le_of_eq (by push_cast; rfl)))
    have t := (abs_add_le (ev2 a y N) (y ^ q * ev2 a y (M₁.map (·.drop q)))).trans (add_le_add g w)
    have Q : (0 : ℝ) < 2 ^ (S * (m - 1)) := by positivity
    rw [c1, abs_mul, abs_of_pos Q] at t
    refine le_of_mul_le_mul_left (t.trans (le_of_eq ?_)) Q
    ring
  have go : ∀ (E : List ℕ) (l : ℕ), l < h ∨ (l : ℝ) < 2 ^ s * a → (l : ℝ) ≤ 2 ^ s * a → boxes H q M.length (Int.pow (Int.ofNat (2 * H)) q)
      (scl S (N.map (evI ((2 * H : ℕ) : ℤ)))) (off H (2 * H) (q * M.length)) ((K - 1) * 2 ^ (S * (m - 1) + S * (M.length - 1))) h l E = true → |ev2 a b M| ≤ K := by
    intro E
    induction E with
    | nil =>
      intro l hl _ g
      rw [boxes, Nat.beq_eq] at g
      subst g
      exact absurd hl (not_or.2 ⟨lt_irrefl _, not_lt.2 a1⟩)
    | cons e E ih =>
      intro l hl la g
      rw [boxes, evF_eq, forceN_eq, forceN_eq, forceN_eq] at g
      simp only [Bool.and_eq_true] at g
      obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := g
      have g1 : l < e := by simpa using g1
      have g2 : e ≤ h := by simpa using g2
      rcases le_or_gt (2 ^ s * a) e with c | c
      · have g3 := Nat.le_of_ble_eq_true g3
        rw [show Int.toNat (Int.pow (Int.ofNat (2 * H)) q) = (2 * H) ^ q from (congrArg Int.toNat (Int.natCast_pow _ _).symm).trans (Int.toNat_natCast _), dl2_eq] at g3
        obtain ⟨z, z1, z2⟩ := hmid g1 la c
        refine fin ?_
        have r := box_ok (B := (K - 1) * 2 ^ (S * (m - 1) + S * (M.length - 1))) (u := ((l + e : ℕ) : ℤ)) (v := ((e - l : ℕ) : ℤ)) RN (by rw [LN]; exact h2) (sz g1 (g2.trans h5)) qN (by rw [LN]; exact g3) z1 y1
        rwa [z2, LN] at r
      · exact ih e (.inr c) c.le g4
  exact go E l (.inl h6) a0 HB

end Mathri.Special.BesselN
