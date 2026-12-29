/-
A cell of a table at arguments that are a little off (`cxF_at`), these being at most `1 + 2^-16`.
-/
module

public import Mathri.Special.BesselJV.F32.CellE
public import Mathri.Special.BesselN.F32.OscPQ
import Mathri.Special.BesselN.F32.TrnEval
import Mathri.Special.BesselN.F32.RowsErr

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.Poly Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK Mathri.Special.BesselK.F32 FloatLib.Floats
open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

section
variable {M : ℝ} (hM : 1 ≤ M)
include hM

private theorem ev_leM {t : ℝ} (ht : |t| ≤ M) : ∀ (n : ℕ) (p : List ℤ), p.length ≤ n → |ev p t| ≤ M ^ n * l1 p
  | _, [], _ => by simp [ev, l1]
  | n + 1, a :: p, h => by
    have i := ev_leM ht n p (by simpa using h)
    have m := one_le_pow₀ hM (n := n + 1)
    have e : ((l1 (a :: p) : ℕ) : ℝ) = |(a : ℝ)| + l1 p := by rw [l1]; exact (Nat.cast_add _ _).trans (by rw [Nat.cast_natAbs, Int.cast_abs])
    rw [ev, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, mul_add]
    refine add_le_add (le_mul_of_one_le_left (abs_nonneg _) m) ?_
    rw [pow_succ', mul_assoc]; exact mul_le_mul ht i (abs_nonneg _) (by linarith only [hM])

private theorem dl_M {t s : ℝ} (ht : |t| ≤ M) (hs : |s| ≤ M) : ∀ (n : ℕ) (p : List ℤ), p.length ≤ n → |ev p t - ev p s| ≤ |t - s| * (M ^ n * dl p)
  | _, [], _ => by simp [ev, dl]
  | n + 1, a :: p, h => by
    have h1 := dl_M ht hs n p (by simpa using h)
    have h2 := ev_leM hM ht n p (by simpa using h)
    have e : ((dl (a :: p) : ℕ) : ℝ) = l1 p + dl p := by rw [dl]; exact Nat.cast_add _ _
    have m0 : 0 ≤ M ^ n := by positivity
    have l0 : (0 : ℝ) ≤ l1 p := Nat.cast_nonneg _
    have a1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (t - s))
    have a2 := mul_le_mul hs h1 (abs_nonneg _) (by linarith only [hM])
    have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left m0 hM) l0) (abs_nonneg (t - s))
    rw [ev, ev, e, show a + t * ev p t - (a + s * ev p s) = (t - s) * ev p t + s * (ev p t - ev p s) by ring, pow_succ']
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith only [a1, a2, a3]

private theorem ev2_leM {a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (n : ℕ) : ∀ (m : ℕ) (N : List (List ℤ)), N.length ≤ m → (∀ r ∈ N, r.length ≤ n) →
    |ev2 a b N| ≤ M ^ (m + n) * ls N
  | _, [], _, _ => by simp [ev2, ls]
  | m + 1, r :: N, h, hr => by
    have i := ev2_leM ha hb n m N (by simpa using h) fun s hs => hr s (List.mem_cons_of_mem _ hs)
    have k := ev_leM hM hb n r (hr r List.mem_cons_self)
    have l0 : (0 : ℝ) ≤ l1 r := Nat.cast_nonneg _
    have p := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by omega : n ≤ m + 1 + n)) l0
    rw [ev2, ls, Nat.cast_add, BesselN.ev1_ev, mul_add]
    refine (abs_add_le _ _).trans (add_le_add (k.trans p) ?_)
    rw [abs_mul, show m + 1 + n = m + n + 1 by ring, pow_succ', mul_assoc]
    exact mul_le_mul ha i (abs_nonneg _) (by linarith only [hM])

theorem ev2_lipM {a b a' b' d : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (ha' : |a'| ≤ M) (hb' : |b'| ≤ M) (h1 : |a - a'| ≤ d) (h2 : |b - b'| ≤ d) (n : ℕ) :
    ∀ (m : ℕ) (N : List (List ℤ)), N.length ≤ m → (∀ r ∈ N, r.length ≤ n) → |ev2 a b N - ev2 a' b' N| ≤ d * (M ^ (m + n) * dls N)
  | _, [], _, _ => by simp [ev2, dls]
  | m + 1, r :: N, hl, hr => by
    have d0 : 0 ≤ d := (abs_nonneg _).trans h1
    have hr' : ∀ s ∈ N, s.length ≤ n := fun s hs => hr s (List.mem_cons_of_mem _ hs)
    have h := ev2_lipM ha hb ha' hb' h1 h2 n m N (by simpa using hl) hr'
    have h3 := (dl_M hM hb hb' n r (hr r List.mem_cons_self)).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have h4 := mul_le_mul h1 (ev2_leM hM ha hb n m N (by simpa using hl) hr') (abs_nonneg _) d0
    rw [← abs_mul] at h4
    have h5 : |a' * (ev2 a b N - ev2 a' b' N)| ≤ M * (d * (M ^ (m + n) * dls N)) := by
      rw [abs_mul]; exact mul_le_mul ha' h (abs_nonneg _) (by linarith only [hM])
    have p1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by omega : n ≤ m + n + 1)) (Nat.cast_nonneg (dl r))) d0
    have p2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by omega : m + n ≤ m + n + 1)) (Nat.cast_nonneg (ls N))) d0
    have p3 : M * (d * (M ^ (m + n) * dls N)) = d * (M ^ (m + n + 1) * dls N) := by rw [pow_succ']; ring
    rw [ev2, ev2, BesselN.ev1_ev, BesselN.ev1_ev, dls, Nat.cast_add, Nat.cast_add, show m + 1 + n = m + n + 1 by ring,
      show ev r b + a * ev2 a b N - (ev r b' + a' * ev2 a' b' N) = ev r b - ev r b' + (a - a') * ev2 a b N + a' * (ev2 a b N - ev2 a' b' N) by ring]
    have t1 := abs_add_le (ev r b - ev r b' + (a - a') * ev2 a b N) (a' * (ev2 a b N - ev2 a' b' N))
    have t2 := abs_add_le (ev r b - ev r b') ((a - a') * ev2 a b N)
    linarith only [h3, h4, h5, t1, t2, p1, p2, p3]
/-- `Σ i·|c_ij|` and `Σ j·|c_ij|`. -/
def ltS : List (List ℤ) → ℕ
  | [] => 0
  | _ :: M => ls M + ltS M
def luS : List (List ℤ) → ℕ
  | [] => 0
  | r :: M => dl r + luS M

theorem ev2_lip2 {a b a' b' d e : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (ha' : |a'| ≤ M) (hb' : |b'| ≤ M) (h1 : |a - a'| ≤ d) (h2 : |b - b'| ≤ e) (n : ℕ) :
    ∀ (m : ℕ) (N : List (List ℤ)), N.length ≤ m → (∀ r ∈ N, r.length ≤ n) →
      |ev2 a b N - ev2 a' b' N| ≤ d * (M ^ (m + n) * ltS N) + e * (M ^ (m + n) * luS N)
  | _, [], _, _ => by simp [ev2, ltS, luS]
  | m + 1, r :: N, hl, hr => by
    have d0 : 0 ≤ d := (abs_nonneg _).trans h1
    have e0 : 0 ≤ e := (abs_nonneg _).trans h2
    have hr' : ∀ s ∈ N, s.length ≤ n := fun s hs => hr s (List.mem_cons_of_mem _ hs)
    have h := ev2_lip2 ha hb ha' hb' h1 h2 n m N (by simpa using hl) hr'
    have h3 := (dl_M hM hb hb' n r (hr r List.mem_cons_self)).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have h4 := mul_le_mul h1 (ev2_leM hM ha hb n m N (by simpa using hl) hr') (abs_nonneg _) d0
    rw [← abs_mul] at h4
    have h5 : |a' * (ev2 a b N - ev2 a' b' N)| ≤ M * (d * (M ^ (m + n) * ltS N) + e * (M ^ (m + n) * luS N)) := by
      rw [abs_mul]; exact mul_le_mul ha' h (abs_nonneg _) (by linarith only [hM])
    have p1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by omega : n ≤ m + n + 1)) (Nat.cast_nonneg (dl r))) e0
    have p2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by omega : m + n ≤ m + n + 1)) (Nat.cast_nonneg (ls N))) d0
    have p3 : M * (d * (M ^ (m + n) * ltS N) + e * (M ^ (m + n) * luS N)) = d * (M ^ (m + n + 1) * ltS N) + e * (M ^ (m + n + 1) * luS N) := by
      rw [pow_succ']; ring
    rw [ev2, ev2, BesselN.ev1_ev, BesselN.ev1_ev, ltS, luS, Nat.cast_add, Nat.cast_add, show m + 1 + n = m + n + 1 by ring,
      show ev r b + a * ev2 a b N - (ev r b' + a' * ev2 a' b' N) = ev r b - ev r b' + (a - a') * ev2 a b N + a' * (ev2 a b N - ev2 a' b' N) by ring]
    have t1 := abs_add_le (ev r b - ev r b' + (a - a') * ev2 a b N) (a' * (ev2 a b N - ev2 a' b' N))
    have t2 := abs_add_le (ev r b - ev r b') ((a - a') * ev2 a b N)
    linarith only [h3, h4, h5, t1, t2, p1, p2, p3]
end

/-- At most 16 rows of 32 entries, `Σ (i + j)·|c_ij| ≤ l·2^120`. -/
def lpOK (N : List (List ℤ)) (l : ℕ) : Bool := decide (N.length ≤ 16) && N.all (fun r => decide (r.length ≤ 32)) && decide (dls N ≤ l * 2 ^ 120)

theorem lp_ok {N : List (List ℤ)} {l : ℕ} (h : lpOK N l = true) {a b a' b' d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h1 : |a - a'| ≤ d) (h2 : |b - b'| ≤ d)
    (hd : d ≤ 1 / 2 ^ 16) : |ev2 a b N / 2 ^ 120 - ev2 a' b' N / 2 ^ 120| ≤ 1001 / 1000 * d * l := by
  simp only [lpOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨l1, l2⟩, l3⟩ := h
  have b1 : ∀ {x y : ℝ}, |x| ≤ 1 → |x - y| ≤ d → |y| ≤ 1 + 1 / 2 ^ 16 := fun {x y} hx h => by
    have := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm] at this; linarith only [this, hx, h, hd]
  have k := ev2_lipM (M := 1 + 1 / 2 ^ 16) (by norm_num) (ha.trans (by norm_num)) (hb.trans (by norm_num)) (b1 ha h1) (b1 hb h2) h1 h2 32 16 N l1 l2
  have l3' : (dls N : ℝ) ≤ l * 2 ^ 120 := by exact_mod_cast l3
  have d0 : 0 ≤ d := (abs_nonneg _).trans h1
  have p : (1 + 1 / 2 ^ 16 : ℝ) ^ (16 + 32) ≤ 1001 / 1000 := by norm_num
  have q := mul_le_mul_of_nonneg_left (mul_le_mul p l3' (Nat.cast_nonneg _) (by norm_num)) d0
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120), div_le_iff₀ (by positivity)]
  linarith only [k, q]

/-- `lpOK` with the two sums apart. -/
def l2OK (N : List (List ℤ)) (l l' : ℕ) : Bool :=
  decide (N.length ≤ 16) && N.all (fun r => decide (r.length ≤ 32)) && decide (ltS N ≤ l * 2 ^ 120) && decide (luS N ≤ l' * 2 ^ 120)

theorem l2_ok {N : List (List ℤ)} {l l' : ℕ} (h : l2OK N l l' = true) {a b a' b' d e : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h1 : |a - a'| ≤ d)
    (h2 : |b - b'| ≤ e) (hd : d ≤ 1 / 2 ^ 16) (he : e ≤ 1 / 2 ^ 16) :
    |ev2 a b N / 2 ^ 120 - ev2 a' b' N / 2 ^ 120| ≤ 1001 / 1000 * (d * l + e * l') := by
  simp only [l2OK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := h
  have b1 : ∀ {x y d : ℝ}, |x| ≤ 1 → |x - y| ≤ d → d ≤ 1 / 2 ^ 16 → |y| ≤ 1 + 1 / 2 ^ 16 := fun {x y d} hx h hd => by
    have := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm] at this; linarith only [this, hx, h, hd]
  have k := ev2_lip2 (M := 1 + 1 / 2 ^ 16) (by norm_num) (ha.trans (by norm_num)) (hb.trans (by norm_num)) (b1 ha h1 hd) (b1 hb h2 he) h1 h2 32 16 N l1 l2
  have l3' : (ltS N : ℝ) ≤ l * 2 ^ 120 := by exact_mod_cast l3
  have l4' : (luS N : ℝ) ≤ l' * 2 ^ 120 := by exact_mod_cast l4
  have p : (1 + 1 / 2 ^ 16 : ℝ) ^ (16 + 32) ≤ 1001 / 1000 := by norm_num
  have q := mul_le_mul_of_nonneg_left (mul_le_mul p l3' (Nat.cast_nonneg _) (by norm_num)) ((abs_nonneg _).trans h1)
  have q' := mul_le_mul_of_nonneg_left (mul_le_mul p l4' (Nat.cast_nonneg _) (by norm_num)) ((abs_nonneg _).trans h2)
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120), div_le_iff₀ (by positivity)]
  linarith only [k, q, q']

/-- **A cell at `t`, `u` within `d` of `a'`, `b'`.** -/
theorem cxF_at (fma : Bool) {sp sq : List (ℕ × ℕ)} {kt ku : ℕ} (hkt : kt ≤ 4) (hku : ku ≤ 5) (hs : sp.length + sq.length ≤ 2 ^ kt) {T : List (BitVec 64)}
    {o o' b l : ℕ} (h : cxOK sp sq ku T o o' b = true) (b1 : 1 ≤ b) (hb : b ≤ 2 ^ 20) (hl : lpOK (cwN sp T o ++ cwN sq T o') l = true)
    {r r' : BitVec 32} (hr : r.toNat = o) (hr' : r'.toNat = o')
    {t u : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1) (fu : Fin64 u) (hu : |val u| ≤ 1) {a' b' d : ℝ} (h1 : |val t - a'| ≤ d) (h2 : |val u - b'| ≤ d)
    (hd : d ≤ 1 / 2 ^ 16) : Fin64 (cxF fma sp sq kt ku T r r' t u) ∧
      |val (cxF fma sp sq kt ku T r r' t u) - ev2 a' b' (cwN sp T o ++ cwN sq T o') / 2 ^ 120| ≤ 67 / 2 ^ 53 * (b : ℝ) + 1001 / 1000 * d * l := by
  obtain ⟨f, e⟩ := cxF_ok fma hkt hku hs h b1 hb hr hr' ft ht fu hu
  exact ⟨f, (abs_sub_le _ _ _).trans (add_le_add e (lp_ok hl ht hu h1 h2 hd))⟩

end Mathri.Special.BesselJV.F32
