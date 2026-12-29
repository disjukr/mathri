/-
The check of a row of the binary64 Bessel functions, for any function `F` around the center `c` of which `Loc` says what is
known: `q` is its Taylor polynomial in units of `2^-K`.

* `regOK`, `regOK_spec`: a row without a zero of `F`, `|s + l - F| ≤ 2^-k/2^53` with `2^-k ≤ |F|`;
* `zerOK`, `zerOK_spec`: a row centred at the double next to a zero, `|s + l - F| ≤ 2^-54·|F|`, from one check for every
  `2^-(k+1) ≤ |z| ≤ 2^-k`;
* `sum_near`: the last addition.
-/
module

public import Mathri.Special.BesselJ.F64.Ker
public import Mathri.Special.F64.LogCell
public import Mathri.Special.Real.CompFast
import Mathri.F64.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Poly Mathri.Erf FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The last addition -/

theorem sum_near {s l : Binary64} {V : ℝ} {k : ℕ} (fs : Fin64 s) (fl : Fin64 l) (h : |val s + val l - V| ≤ 1 / 2 ^ (k + 53))
    (hk : 1 / 2 ^ k ≤ |V|) (hV : |V| ≤ 2 ^ 60) : Fin64 (s + l) ∧ |val (s + l) - V| ≤ ulp V := by
  have e : (1 : ℝ) / 2 ^ (k + 53) = 1 / 2 ^ k / 2 ^ 53 := by rw [pow_add, div_div]
  have k1 : (1 : ℝ) / 2 ^ k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have h1 := abs_le_of_sub h
  obtain ⟨f, v⟩ := add_ok fs fl (by rw [e] at h1; linarith only [h1, hV, k1])
  refine ⟨f, ?_⟩
  rw [v]
  have hu := ulp_ge_pow (v := V) (E := -k) (by rwa [zpow_neg, zpow_natCast, ← one_div])
  rw [show (-(k : ℤ) - 52) = -(k : ℤ) + (-52) by ring, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast,
    show (2 : ℝ) ^ (-52 : ℤ) = 2 / 2 ^ 53 by norm_num, ← one_div] at hu
  rw [e] at h
  exact faithful (by linarith only [h, hu])

/-! ## The polynomial of a row -/

/-- The words in units of `2^-K`. -/
def fw (K w : ℕ) : ℤ := ⌊dq w * 2 ^ K⌋

/-- The coefficients of `(rowT(z) - h)/z`. -/
def cf (K : ℕ) (ws : List ℕ) : List ℤ := ⌊(dq (ws.getD 2 0) + dq (ws.getD 3 0)) * 2 ^ K⌋ :: (ws.drop 4).map (fw K)

private theorem dq_wv {w : ℕ} (h : isFinW w = true) : wv w = dq w := (of_decodes (decodes_dq h)).2

private theorem fl_err {K : ℕ} (a : ℚ) : |2 ^ K * (a : ℝ) - (⌊a * 2 ^ K⌋ : ℤ)| ≤ 1 := by
  have f1 : ((⌊a * 2 ^ K⌋ : ℤ) : ℝ) ≤ a * 2 ^ K := by exact_mod_cast Int.floor_le (a * 2 ^ K)
  have f2 : (a : ℝ) * 2 ^ K ≤ (⌊a * 2 ^ K⌋ : ℤ) + 1 := by exact_mod_cast (Int.lt_floor_add_one (a * 2 ^ K)).le
  rw [abs_le]; constructor <;> linarith only [f1, f2]

private theorem fw_err {K : ℕ} {z : ℝ} (hz : |z| ≤ 1 / 2) : ∀ {ws : List ℕ}, ws.all isFinW = true →
    |2 ^ K * evw ws z - ev (ws.map (fw K)) z| ≤ 2
  | [], _ => by simp [evw, ev]
  | w :: ws, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ih := fw_err (K := K) hz h.2
    have k := fl_err (K := K) (dq w)
    have m := mul_le_mul hz ih (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at m
    rw [List.map_cons, evw, ev, show val (SL.word w) = dq w from dq_wv h.1]
    rw [show 2 ^ K * ((dq w : ℝ) + z * evw ws z) - ((fw K w : ℤ) + z * ev (ws.map (fw K)) z) =
      (2 ^ K * (dq w : ℝ) - (⌊dq w * 2 ^ K⌋ : ℤ)) + z * (2 ^ K * evw ws z - ev (ws.map (fw K)) z) by rw [fw]; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [k, m]

private theorem rowQ_eq {ws : List ℕ} (h : ws.length = 15) (z : ℝ) :
    rowQ ws z = wv (ws.getD 2 0) + wv (ws.getD 3 0) + z * evw (ws.drop 4) z := by
  match ws, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14], _ =>
    simp only [rowQ, evw, wv, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, mul_zero, add_zero]

private theorem all_get {p : ℕ → Bool} {ws : List ℕ} (h : ws.all p = true) {i : ℕ} (hi : i < ws.length) : p (ws.getD i 0) = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.all_eq_true.1 h _ (List.getElem_mem hi)

private theorem cf_err {K : ℕ} {ws : List ℕ} (hl : ws.length = 15) (hf : ws.all isFinW = true) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |2 ^ K * rowQ ws z - ev (cf K ws) z| ≤ 2 := by
  have h2 := dq_wv (all_get hf (i := 2) (by omega))
  have h3 := dq_wv (all_get hf (i := 3) (by omega))
  have k := fl_err (K := K) (dq (ws.getD 2 0) + dq (ws.getD 3 0))
  have t := fw_err (K := K) hz (ws := ws.drop 4)
    (List.all_eq_true.2 fun x hx => List.all_eq_true.1 hf x (List.mem_of_mem_drop hx))
  have m := mul_le_mul hz t (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at m
  rw [rowQ_eq hl, cf, ev, h2, h3]
  push_cast at k
  rw [show ∀ a b E f e : ℝ, 2 ^ K * (a + b + z * E) - (f + z * e) = (2 ^ K * (a + b) - f) + z * (2 ^ K * E - e) from
    fun a b E f e => by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [k, m]

/-! ## What is known of the function -/

/-- `q` approximates `2^K·F(c + z)`, for `z` between `(b - w)/2^s` and `(b + w)/2^s`. -/
def Loc (F : ℝ → ℝ) (c : ℝ) (K : ℕ) (q : List ℤ) (B r s : ℕ) (b w : ℤ) : Prop :=
  ∀ z : ℝ, ((b : ℝ) - w) / 2 ^ s ≤ z → z ≤ ((b : ℝ) + w) / 2 ^ s → |2 ^ K * F (c + z) - ev q z| ≤ r + |z| * B

theorem ev_head (q : List ℤ) (z : ℝ) : ev q z = q.headD 0 + z * ev q.tail z := by cases q <;> simp [ev]

/-- The coefficients in units of `2^h`, rounded down. -/
def shr (h : ℕ) (q : List ℤ) : List ℤ := q.map (· / 2 ^ h)

theorem shr_err {h : ℕ} {z : ℝ} (hz : |z| ≤ 1 / 2) : ∀ q : List ℤ, |ev q z - 2 ^ h * ev (shr h q) z| ≤ 2 ^ h * 2
  | [] => by simp [shr, ev]
  | a :: q => by
    have ih := shr_err (h := h) hz q
    have m := mul_le_mul hz ih (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at m
    have hp : (0 : ℤ) < 2 ^ h := by positivity
    have a1 : ((a / 2 ^ h : ℤ) : ℝ) * 2 ^ h ≤ a := by exact_mod_cast Int.ediv_mul_le a hp.ne'
    have a2 : (a : ℝ) ≤ ((a / 2 ^ h : ℤ) : ℝ) * 2 ^ h + 2 ^ h := by
      have := (Int.lt_ediv_add_one_mul_self a hp).le
      rw [add_mul, one_mul] at this
      exact_mod_cast this
    have a3 : |(a : ℝ) - 2 ^ h * (a / 2 ^ h : ℤ)| ≤ 2 ^ h := by rw [abs_le]; constructor <;> linarith only [a1, a2, show (0 : ℝ) < 2 ^ h by positivity]
    rw [shr, List.map_cons, ev, ev, show (a : ℝ) + z * ev q z - 2 ^ h * ((a / 2 ^ h : ℤ) + z * ev (q.map (· / 2 ^ h)) z) =
      ((a : ℝ) - 2 ^ h * (a / 2 ^ h : ℤ)) + z * (ev q z - 2 ^ h * ev (shr h q) z) by rw [shr]; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [a3, m]

/-- The error of the polynomial from its bound in units of `2^-100`. -/
def eP (K E : ℕ) : ℕ := (E + 2) * 2 ^ (K - 100)

/-- The checks common to the rows: `E` bounds the error of the polynomial, in units of `2^-100`. -/
def polOK (K : ℕ) (ws : List ℕ) (q : List ℤ) (s : ℕ) (b w : ℤ) (E : ℕ) : Bool :=
  decide (ws.length = 15) && ws.all isFinW && decide ((b.natAbs + w.natAbs) * 2 ≤ 2 ^ s) &&
    supIv s b w (shr (K - 100) (add q.tail (smul (-1) (cf K ws)))) E

/-- The error at the center. -/
def dC (K : ℕ) (ws : List ℕ) (q : List ℤ) (r : ℕ) : ℕ :=
  (⌊(dq (ws.getD 0 0) + dq (ws.getD 1 0)) * 2 ^ K⌋ - q.headD 0).natAbs + 1 + r

theorem win_le {s : ℕ} {b w : ℤ} {z : ℝ} (h1 : ((b : ℝ) - w) / 2 ^ s ≤ z) (h2 : z ≤ ((b : ℝ) + w) / 2 ^ s) :
    |z| ≤ ((b.natAbs + w.natAbs : ℕ) : ℝ) / 2 ^ s := by
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  rw [div_le_iff₀ hs] at h1
  rw [le_div_iff₀ hs] at h2 ⊢
  have e : |z| * 2 ^ s = |z * 2 ^ s| := by rw [abs_mul, abs_of_pos hs]
  rw [e]
  push_cast [Nat.cast_natAbs]
  rw [abs_le]
  constructor <;> linarith only [h1, h2, neg_abs_le (b : ℝ), le_abs_self (b : ℝ), le_abs_self (w : ℝ)]

theorem polOK_spec {F : ℝ → ℝ} {c : ℝ} {K : ℕ} {ws : List ℕ} {q : List ℤ} {B r s E : ℕ} {b w : ℤ} (hF : Loc F c K q B r s b w)
    (h : polOK K ws q s b w E = true) {z : ℝ} (h1 : ((b : ℝ) - w) / 2 ^ s ≤ z) (h2 : z ≤ ((b : ℝ) + w) / 2 ^ s) :
    |z| ≤ 1 / 2 ∧ |2 ^ K * rowT ws z - 2 ^ K * F (c + z)| ≤ dC K ws q r + |z| * (eP K E + B + 2 : ℕ) := by
  simp only [polOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hf⟩, hm⟩, hs⟩ := h
  have hz : |z| ≤ 1 / 2 := (win_le h1 h2).trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]; exact_mod_cast hm)
  refine ⟨hz, ?_⟩
  have k0 := dq_wv (all_get hf (i := 0) (by omega))
  have k1 := dq_wv (all_get hf (i := 1) (by omega))
  have e0 := fl_err (K := K) (dq (ws.getD 0 0) + dq (ws.getD 1 0))
  have e1 := cf_err (K := K) hl hf hz
  have e2 : |ev (add q.tail (smul (-1) (cf K ws))) z| ≤ eP K E := by
    have a1 := supIv_spec hs h1 h2
    have a2 := shr_err (h := K - 100) hz (add q.tail (smul (-1) (cf K ws)))
    have a3 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 2 ^ (K - 100) by positivity)
    rw [← abs_of_pos (show (0 : ℝ) < 2 ^ (K - 100) by positivity), ← abs_mul] at a3
    have a4 := abs_sub_abs_le_abs_sub (ev (add q.tail (smul (-1) (cf K ws))) z) (2 ^ (K - 100) * ev (shr (K - 100) (add q.tail (smul (-1) (cf K ws)))) z)
    rw [abs_of_pos (show (0 : ℝ) < 2 ^ (K - 100) by positivity)] at a3
    unfold eP; push_cast
    linarith only [a2, a3, a4]
  have e3 := hF z h1 h2
  rw [ev_add, ev_smul] at e2
  rw [rowT, k0, k1]
  push_cast at e0 e2
  set Q := rowQ ws z
  set h' := ⌊(dq (ws.getD 0 0) + dq (ws.getD 1 0)) * 2 ^ K⌋
  have e5 : |((h' : ℤ) : ℝ) - q.headD 0| = ((h' - q.headD 0).natAbs : ℝ) := by rw [Nat.cast_natAbs]; push_cast; rfl
  have hd : ((dC K ws q r : ℕ) : ℝ) = ((h' - q.headD 0).natAbs : ℝ) + 1 + r := by unfold dC; push_cast; rfl
  rw [hd, ← e5]
  have m1 : |z * (2 ^ K * Q - ev (cf K ws) z)| ≤ |z| * 2 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
  have m2 : |z * (ev q.tail z + -1 * ev (cf K ws) z)| ≤ |z| * eP K E := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
  set H := (dq (ws.getD 0 0) : ℝ) + dq (ws.getD 1 0)
  rw [show 2 ^ K * (H + z * Q) - 2 ^ K * F (c + z) = (2 ^ K * H - (h' : ℤ)) + ((h' : ℤ) - q.headD 0) +
    z * (2 ^ K * Q - ev (cf K ws) z) - z * (ev q.tail z + -1 * ev (cf K ws) z) -
      (2 ^ K * F (c + z) - ev q z) by rw [ev_head q]; ring]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_)
  push_cast
  linarith only [e0, e3, m1, m2]

/-! ## Lower bounds -/

/-- `|Q| ≥ m` up to `hi/2^s` from the interval that ends at `u/2^s` on, by pieces `(b, a, M)`. -/
def lowL (s : ℕ) (Q : List ℤ) (m : ℕ) (hi : ℤ) : List (ℤ × ℤ × ℤ) → ℤ → Bool
  | [], _ => false
  | (b, a, M) :: l, u => decide (b - a ≤ u) && decide (m ≤ M.natAbs) && supL s b a (add Q [-M]) (M.natAbs - m) &&
      (decide (hi ≤ b + a) || lowL s Q m hi l (b + a))

theorem lowL_spec {s : ℕ} {Q : List ℤ} {m : ℕ} {hi : ℤ} {t : ℝ} (ht : t ≤ hi / 2 ^ s) :
    ∀ (l : List (ℤ × ℤ × ℤ)) (u : ℤ), lowL s Q m hi l u = true → (u : ℝ) / 2 ^ s ≤ t → (m : ℝ) ≤ |ev Q t|
  | [], u, h, _ => absurd h Bool.false_ne_true
  | (b, a, M) :: l, u, h, h1 => by
    have hs : (0 : ℝ) < 2 ^ s := by positivity
    simp only [lowL, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := h
    by_cases h6 : t ≤ (b + a : ℝ) / 2 ^ s
    · have h2' : (b : ℝ) - a ≤ u := by exact_mod_cast h2
      have k := supL_spec h4 ((div_le_div_of_nonneg_right h2' hs.le).trans h1) h6
      rw [ev_add, Nat.cast_sub h3, Nat.cast_natAbs, Int.cast_abs] at k
      simp only [ev, mul_zero, add_zero, Int.cast_neg] at k
      have := abs_sub_abs_le_abs_sub (M : ℝ) (M + (ev Q t - M))
      rw [show (M : ℝ) - (M + (ev Q t - M)) = -(ev Q t + -M) by ring, abs_neg, show (M : ℝ) + (ev Q t - M) = ev Q t by ring] at this
      linarith only [this, k]
    · rcases h5 with h5 | h5
      · have : (hi : ℝ) ≤ b + a := by exact_mod_cast h5
        exact absurd (ht.trans (div_le_div_of_nonneg_right this hs.le)) h6
      · exact lowL_spec ht l (b + a) h5 (by push_cast; exact (not_le.1 h6).le)

/-- What an `Er` of `kerOK` is in units of `2^-K`. -/
def erK (K Er : ℕ) : ℕ := Er / 2 ^ (256 - K) + 1

theorem erK_spec {K Er : ℕ} (hK : K ≤ 256) {v : ℝ} (h : |v| ≤ Er / 2 ^ 256) : |2 ^ K * v| ≤ erK K Er := by
  have hp : (0 : ℝ) < 2 ^ K := by positivity
  rw [abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left h hp.le).trans ?_
  have k := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := Er) (b := 2 ^ (256 - K)) (by positivity)).le
  have e : (2 : ℝ) ^ 256 = 2 ^ K * 2 ^ (256 - K) := by rw [← pow_add, Nat.add_sub_cancel' hK]
  rw [e, ← mul_div_assoc, mul_div_mul_left _ _ hp.ne', div_le_iff₀ (by positivity)]
  unfold erK
  push_cast at k ⊢
  linarith only [k]

/-- `|z| ≤ m/2^s`. -/
def zR (s m : ℕ) : SL.AV := ⟨m * 2 ^ (256 - s), 0, 0, 0, 1074⟩

theorem zR_good {s m : ℕ} (hs : s ≤ 256) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ (m : ℝ) / 2 ^ s) : (zR s m).Good 1 z (val z) := by
  refine good_of fz ?_ (by rw [Nat.cast_zero]; positivity) (by rw [sub_self, abs_zero, zero_mul, Nat.cast_zero]) fun h => absurd h (lt_irrefl _)
  have e : (2 : ℝ) ^ 256 = 2 ^ s * 2 ^ (256 - s) := by rw [← pow_add, Nat.add_sub_cancel' hs]
  have := mul_le_mul_of_nonneg_right hz (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
  push_cast
  refine this.trans (le_of_eq ?_)
  rw [e]; field_simp

/-! ## A row without a zero -/

structure RC where
  s : ℕ
  b : ℤ
  w : ℤ
  E : ℕ
  Er : ℕ
  k : ℕ
  m : ℕ
  l : List (ℤ × ℤ × ℤ)

/-- The check; `m` is a lower bound of `|q|` in units of `2^-40`. -/
def regOK (K : ℕ) (ws : List ℕ) (q : List ℤ) (B r : ℕ) (C : RC) : Bool :=
  polOK K ws q C.s C.b C.w C.E && kerOK (zR C.s (C.b.natAbs + C.w.natAbs)) ws C.Er &&
    decide (40 ≤ K ∧ K ≤ 256 ∧ C.s ≤ 256) &&
    lowL C.s (shr (K - 40) q) C.m (C.b + C.w) C.l (C.b - C.w) &&
    decide (((erK K C.Er + dC K ws q r) * 2 ^ C.s + (C.b.natAbs + C.w.natAbs) * (eP K C.E + B + 2)) * 2 ^ (C.k + 53) ≤
      2 ^ K * 2 ^ C.s) &&
    decide (2 ^ K + (2 ^ (K - 40) * 2 + r + B) * 2 ^ C.k ≤ 2 ^ (K - 40) * C.m * 2 ^ C.k)

/-- The check of `|error| ≤ |F|/X`. -/
def regX (X K : ℕ) (ws : List ℕ) (q : List ℤ) (B r : ℕ) (C : RC) : Bool :=
  polOK K ws q C.s C.b C.w C.E && kerOK (zR C.s (C.b.natAbs + C.w.natAbs)) ws C.Er &&
    decide (40 ≤ K ∧ K ≤ 256 ∧ C.s ≤ 256) &&
    lowL C.s (shr (K - 40) q) C.m (C.b + C.w) C.l (C.b - C.w) &&
    decide (((erK K C.Er + dC K ws q r) * 2 ^ C.s + (C.b.natAbs + C.w.natAbs) * (eP K C.E + B + 2)) * X +
      (2 ^ (K - 40) * 2 + r + B) * 2 ^ C.s ≤ 2 ^ (K - 40) * C.m * 2 ^ C.s)

private theorem reg_err (f : Bool) {F : ℝ → ℝ} {c : ℝ} {K : ℕ} {ws : List ℕ} {q : List ℤ} {B r : ℕ} {C : RC}
    (hF : Loc F c K q B r C.s C.b C.w) (hp : polOK K ws q C.s C.b C.w C.E = true)
    (hk : kerOK (zR C.s (C.b.natAbs + C.w.natAbs)) ws C.Er = true) (hK : K ≤ 256) (hs : C.s ≤ 256) {z : Binary64} (fz : Fin64 z)
    (h1 : ((C.b : ℝ) - C.w) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.b : ℝ) + C.w) / 2 ^ C.s) :
    Fin64 (kerV f (wf ws) z).1 ∧ Fin64 (kerV f (wf ws) z).2 ∧
      2 ^ K * |val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2 - F (c + val z)| * 2 ^ C.s ≤
        (erK K C.Er + dC K ws q r) * 2 ^ C.s + ((C.b.natAbs : ℝ) + C.w.natAbs) * ((eP K C.E : ℝ) + B + 2) := by
  obtain ⟨hz, k1⟩ := polOK_spec hF hp h1 h2
  have hw := win_le h1 h2
  obtain ⟨f1, f2, k2⟩ := ker_close f hk (zR_good hs fz hw) (hz.trans (by norm_num))
  refine ⟨f1, f2, ?_⟩
  have k3 := erK_spec hK k2
  push_cast at k1 hw
  set V := val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2
  set m : ℝ := (C.b.natAbs : ℝ) + C.w.natAbs
  have hs0 : (0 : ℝ) < 2 ^ C.s := by positivity
  have hK1 : (0 : ℝ) < 2 ^ K := by positivity
  have hS : (0 : ℝ) ≤ (eP K C.E : ℝ) + B + 2 := by positivity
  have a := abs_add_le (2 ^ K * (V - rowT ws (val z))) (2 ^ K * rowT ws (val z) - 2 ^ K * F (c + val z))
  rw [show 2 ^ K * (V - rowT ws (val z)) + (2 ^ K * rowT ws (val z) - 2 ^ K * F (c + val z)) = 2 ^ K * (V - F (c + val z)) by ring,
    abs_mul, abs_of_pos hK1] at a
  have b := mul_le_mul_of_nonneg_right hw hS
  have b' : m / 2 ^ C.s * ((eP K C.E : ℝ) + B + 2) * 2 ^ C.s = m * ((eP K C.E : ℝ) + B + 2) := by field_simp
  rw [← b']
  have := mul_le_mul_of_nonneg_right (a.trans (add_le_add k3 (k1.trans (add_le_add le_rfl b)))) hs0.le
  linarith only [this]

private theorem reg_low {F : ℝ → ℝ} {c : ℝ} {K : ℕ} {q : List ℤ} {B r : ℕ} {C : RC} (hF : Loc F c K q B r C.s C.b C.w)
    (hl : lowL C.s (shr (K - 40) q) C.m (C.b + C.w) C.l (C.b - C.w) = true) {z : ℝ} (hz : |z| ≤ 1 / 2)
    (h1 : ((C.b : ℝ) - C.w) / 2 ^ C.s ≤ z) (h2 : z ≤ ((C.b : ℝ) + C.w) / 2 ^ C.s) :
    (2 : ℝ) ^ (K - 40) * C.m - (2 ^ (K - 40) * 2 + r + B) ≤ 2 ^ K * |F (c + z)| := by
  have g1 := lowL_spec (t := z) (by push_cast; exact h2) C.l (C.b - C.w) hl (by push_cast; exact h1)
  have g2 := shr_err (h := K - 40) hz q
  have g3 := hF _ h1 h2
  have hh : (0 : ℝ) < 2 ^ (K - 40) := by positivity
  have hK1 : (0 : ℝ) < 2 ^ K := by positivity
  have bz : |z| * B ≤ B := mul_le_of_le_one_left (Nat.cast_nonneg _) (hz.trans (by norm_num))
  have g5 := mul_le_mul_of_nonneg_left g1 hh.le
  have a1 := abs_sub_abs_le_abs_sub (2 ^ (K - 40) * ev (shr (K - 40) q) z) (2 ^ K * F (c + z))
  have a2 : |2 ^ (K - 40) * ev (shr (K - 40) q) z - 2 ^ K * F (c + z)| ≤ 2 ^ (K - 40) * 2 + r + B := by
    rw [show 2 ^ (K - 40) * ev (shr (K - 40) q) z - 2 ^ K * F (c + z) =
      -(ev q z - 2 ^ (K - 40) * ev (shr (K - 40) q) z) - (2 ^ K * F (c + z) - ev q z) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith only [g2, g3, bz]
  rw [abs_mul, abs_of_pos hh, abs_mul, abs_of_pos hK1] at a1
  linarith only [a1, a2, g5]

/-- **A row without a zero.** -/
theorem regOK_spec (f : Bool) {F : ℝ → ℝ} {c : ℝ} {K : ℕ} {ws : List ℕ} {q : List ℤ} {B r : ℕ} {C : RC}
    (hF : Loc F c K q B r C.s C.b C.w) (h : regOK K ws q B r C = true) {z : Binary64} (fz : Fin64 z)
    (h1 : ((C.b : ℝ) - C.w) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.b : ℝ) + C.w) / 2 ^ C.s) :
    Fin64 (kerV f (wf ws) z).1 ∧ Fin64 (kerV f (wf ws) z).2 ∧
      |val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2 - F (c + val z)| ≤ 1 / 2 ^ (C.k + 53) ∧ 1 / 2 ^ C.k ≤ |F (c + val z)| := by
  simp only [regOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hk⟩, -, hK, hs⟩, hl⟩, hE⟩, hlo⟩ := h
  obtain ⟨f1, f2, t⟩ := reg_err f hF hp hk hK hs fz h1 h2
  have hK1 : (0 : ℝ) < 2 ^ K := by positivity
  refine ⟨f1, f2, ?_, ?_⟩
  · have hE' := (Nat.cast_le (α := ℝ)).2 hE
    push_cast at hE'
    rw [le_div_iff₀ (by positivity)]
    have t2 := (mul_le_mul_of_nonneg_right t (by positivity : (0 : ℝ) ≤ 2 ^ (C.k + 53))).trans hE'
    refine le_of_mul_le_mul_left ?_ (mul_pos hK1 (by positivity : (0 : ℝ) < 2 ^ C.s))
    linarith only [t2]
  · have hlo' := (Nat.cast_le (α := ℝ)).2 hlo
    push_cast at hlo'
    have hk0 : (0 : ℝ) < 2 ^ C.k := by positivity
    rw [div_le_iff₀ hk0]
    refine le_of_mul_le_mul_left ?_ hK1
    have := mul_le_mul_of_nonneg_right (reg_low hF hl (polOK_spec hF hp h1 h2).1 h1 h2) hk0.le
    linarith only [this, hlo']

/-- A row without a zero, within `|F|/X`. -/
theorem regX_spec (f : Bool) {F : ℝ → ℝ} {c : ℝ} {X K : ℕ} {ws : List ℕ} {q : List ℤ} {B r : ℕ} {C : RC} (hX : 0 < X)
    (hF : Loc F c K q B r C.s C.b C.w) (h : regX X K ws q B r C = true) {z : Binary64} (fz : Fin64 z)
    (h1 : ((C.b : ℝ) - C.w) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.b : ℝ) + C.w) / 2 ^ C.s) :
    Fin64 (kerV f (wf ws) z).1 ∧ Fin64 (kerV f (wf ws) z).2 ∧
      |val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2 - F (c + val z)| ≤ 1 / X * |F (c + val z)| := by
  simp only [regX, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, hk⟩, -, hK, hs⟩, hl⟩, hE⟩ := h
  obtain ⟨f1, f2, t⟩ := reg_err f hF hp hk hK hs fz h1 h2
  refine ⟨f1, f2, ?_⟩
  have hK1 : (0 : ℝ) < 2 ^ K := by positivity
  have hs0 : (0 : ℝ) < 2 ^ C.s := by positivity
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hE' := (Nat.cast_le (α := ℝ)).2 hE
  push_cast at hE'
  have t1 := mul_le_mul_of_nonneg_right t hX'.le
  have t2 := mul_le_mul_of_nonneg_right (reg_low hF hl (polOK_spec hF hp h1 h2).1 h1 h2) hs0.le
  rw [one_div_mul_eq_div, le_div_iff₀ hX']
  refine le_of_mul_le_mul_left ?_ (mul_pos hK1 hs0)
  linarith only [t1, t2, hE']

/-! ## A row next to a zero -/

/-- The check for `2^-n ≤ |z| ≤ 2^-k`. -/
def zerK (X K : ℕ) (ws : List ℕ) (q : List ℤ) (B r E m k n Er : ℕ) : Bool :=
  relOK k n ws Er &&
    decide ((dC K ws q r * X + (q.headD 0).natAbs + r) * 2 ^ n + (erK K Er + E + B + 2) * X + B + 2 ^ (K - 40) * 2 ≤
      2 ^ (K - 40) * m)

/-- `u'/2^s ≤ |z| ≤ u/2^s`. -/
def zB (s u' u : ℕ) : SL.AV := ⟨u * 2 ^ (256 - s), u' * 2 ^ (256 - s), 0, 0, 1074⟩

theorem zB_good {s u' u : ℕ} (hs : s ≤ 256) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ (u : ℝ) / 2 ^ s) (hz' : (u' : ℝ) / 2 ^ s ≤ |val z|) :
    (zB s u' u).Good 1 z (val z) := by
  have e : (2 : ℝ) ^ 256 = 2 ^ s * 2 ^ (256 - s) := by rw [← pow_add, Nat.add_sub_cancel' hs]
  have t : ∀ v : ℝ, v / 2 ^ s * 2 ^ 256 = v * 2 ^ (256 - s) := fun v => by rw [e]; field_simp
  refine good_of fz ?_ ?_ (by rw [sub_self, abs_zero, zero_mul, Nat.cast_zero]) fun h => absurd h (lt_irrefl _)
  · push_cast; rw [← t]; exact mul_le_mul_of_nonneg_right hz (by positivity)
  · push_cast; rw [← t]; exact mul_le_mul_of_nonneg_right hz' (by positivity)

/-- The check for `u'/2^s ≤ |z| ≤ u/2^s`. -/
def zerK' (X K : ℕ) (ws : List ℕ) (q : List ℤ) (B r E m s u' u Er : ℕ) : Bool :=
  decide (0 < u') && kerOK (zB s u' u) ws Er &&
    decide (((erK K Er + dC K ws q r) * X + (q.headD 0).natAbs + r) * 2 ^ s + u' * ((E + B + 2) * X + B + 2 ^ (K - 40) * 2) ≤
      u' * (2 ^ (K - 40) * m))

/-- `zerK'` for the intervals that end at `u` and the lower ends before it, down to `2^-k`. -/
def zerU (X K : ℕ) (ws : List ℕ) (q : List ℤ) (B r E m s k : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], u => decide (u * 2 ^ k ≤ 2 ^ s)
  | (u', e) :: us, u => zerK' X K ws q B r E m s u' u e && zerU X K ws q B r E m s k us u'

theorem zerU_spec {X K : ℕ} {ws : List ℕ} {q : List ℤ} {B r E m s k : ℕ} {z : ℝ} : ∀ (us : List (ℕ × ℕ)) (u : ℕ),
    zerU X K ws q B r E m s k us u = true → |z| ≤ (u : ℝ) / 2 ^ s → |z| ≤ 1 / 2 ^ k ∨
      ∃ u' u e, zerK' X K ws q B r E m s u' u e = true ∧ |z| ≤ (u : ℝ) / 2 ^ s ∧ (u' : ℝ) / 2 ^ s ≤ |z|
  | [], u, h, h1 => .inl (h1.trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast of_decide_eq_true h))
  | (u', e) :: us, u, h, h1 => by
    rw [zerU, Bool.and_eq_true] at h
    rcases le_total ((u' : ℝ) / 2 ^ s) |z| with h3 | h3
    · exact .inr ⟨u', u, e, h.1, h1, h3⟩
    · exact zerU_spec us u' h.2 h3

/-- The check: `C.m` is a lower bound of the slope in units of `2^-40`, `C.k` the first `k`, `es` the errors, `C.Er` the
error at the center; with `nc`, nothing is claimed at `z = 0`; the error is at most `|F|/X`. -/
def zerOK (nc : Bool) (X K : ℕ) (ws : List ℕ) (q : List ℤ) (B r : ℕ) (C : RC) (us : List (ℕ × ℕ)) (n Er : ℕ) : Bool :=
  polOK K ws q C.s C.b C.w C.E && decide (40 ≤ K ∧ K ≤ 256 ∧ C.s ≤ 256) &&
    lowL C.s (shr (K - 40) q.tail) C.m (C.b + C.w) C.l (C.b - C.w) &&
    zerU X K ws q B r (eP K C.E) C.m C.s C.k us (C.b.natAbs + C.w.natAbs) &&
    (nc || (kerOK ⟨0, 0, 0, 0, 1074⟩ ws C.Er && decide ((erK K C.Er + dC K ws q r) * X + r ≤ (q.headD 0).natAbs))) &&
    zerK X K ws q B r (eP K C.E) C.m C.k n Er

/-- **A row next to a zero.** -/
theorem zerOK_spec (f : Bool) {F : ℝ → ℝ} {c : ℝ} {X K : ℕ} {ws : List ℕ} {q : List ℤ} {B r : ℕ} {C : RC} {us : List (ℕ × ℕ)} {n Er : ℕ} {nc : Bool} (hX : 0 < X)
    (hF : Loc F c K q B r C.s C.b C.w) (h : zerOK nc X K ws q B r C us n Er = true) {z : Binary64} (fz : Fin64 z)
    (h1 : ((C.b : ℝ) - C.w) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.b : ℝ) + C.w) / 2 ^ C.s)
    (hg : (val z = 0 ∧ nc = false) ∨ 1 / 2 ^ n ≤ |val z|) :
    Fin64 (kerV f (wf ws) z).1 ∧ Fin64 (kerV f (wf ws) z).2 ∧
      |val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2 - F (c + val z)| ≤ 1 / X * |F (c + val z)| := by
  simp only [zerOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hK0, hK, hs⟩, hl⟩, hw⟩, hct⟩, hz⟩ := h
  obtain ⟨hz2, k1⟩ := polOK_spec hF hp h1 h2
  have hK1 : (0 : ℝ) < 2 ^ K := by positivity
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hz1 : |val z| ≤ 1 := hz2.trans (by norm_num)
  have q0 : |((q.headD 0 : ℤ) : ℝ)| = ((q.headD 0).natAbs : ℝ) := by rw [Nat.cast_natAbs]; push_cast; rfl
  -- from the bounds in units of `2^-K`
  have fin : ∀ {V e l : ℝ}, |2 ^ K * (V - rowT ws (val z))| ≤ e → l ≤ 2 ^ K * |F (c + val z)| →
      (e + (dC K ws q r + |val z| * (eP K C.E + B + 2 : ℕ))) * X ≤ l → |V - F (c + val z)| ≤ 1 / X * |F (c + val z)| := fun {V e l} a b d => by
    have a1 := abs_add_le (2 ^ K * (V - rowT ws (val z))) (2 ^ K * rowT ws (val z) - 2 ^ K * F (c + val z))
    rw [show 2 ^ K * (V - rowT ws (val z)) + (2 ^ K * rowT ws (val z) - 2 ^ K * F (c + val z)) = 2 ^ K * (V - F (c + val z)) by ring,
      abs_mul, abs_of_pos hK1] at a1
    have a2 := mul_le_mul_of_nonneg_right (a1.trans (add_le_add a k1)) hX'.le
    rw [one_div_mul_eq_div, le_div_iff₀ hX']
    refine le_of_mul_le_mul_left ?_ hK1
    linarith only [a2, b, d]
  rcases hg with ⟨h0, hnc⟩ | hg
  · obtain ⟨hk0, hE0⟩ := hct.resolve_left (by rw [hnc]; exact Bool.false_ne_true)
    obtain ⟨f1, f2, k2⟩ := ker_close f hk0 (good_of fz (by simp [h0]) (by simp) (by simp) fun h => absurd h (lt_irrefl _)) hz1
    refine ⟨f1, f2, fin (erK_spec hK k2) (l := (q.headD 0).natAbs - r) ?_ ?_⟩
    · have g4 := hF _ h1 h2
      rw [ev_head, h0, add_zero, abs_zero, zero_mul, zero_mul, add_zero, add_zero] at g4
      rw [h0, add_zero, ← q0, ← abs_of_pos hK1, ← abs_mul]
      have := abs_sub_abs_le_abs_sub ((q.headD 0 : ℤ) : ℝ) (2 ^ K * F c)
      rw [abs_sub_comm] at this
      linarith only [this, g4]
    · have hE' := (Nat.cast_le (α := ℝ)).2 hE0
      push_cast at hE'
      rw [h0, abs_zero, zero_mul]
      linarith only [hE']
  · -- `|F|` from the slope
    have hlow : |val z| * (2 ^ (K - 40) * C.m - 2 ^ (K - 40) * 2 - B) - (q.headD 0).natAbs - r ≤ 2 ^ K * |F (c + val z)| := by
      have g1 := lowL_spec (t := val z) (by push_cast; exact h2) C.l (C.b - C.w) hl (by push_cast; exact h1)
      have g2 := shr_err (h := K - 40) hz2 q.tail
      have g3 := hF _ h1 h2
      have hh : (0 : ℝ) < 2 ^ (K - 40) := by positivity
      have a0 := abs_sub_abs_le_abs_sub (2 ^ (K - 40) * ev (shr (K - 40) q.tail) (val z)) (ev q.tail (val z))
      rw [abs_mul, abs_of_pos hh, abs_sub_comm] at a0
      have g5 := mul_le_mul_of_nonneg_left g1 hh.le
      have g6 : (2 : ℝ) ^ (K - 40) * C.m - 2 ^ (K - 40) * 2 ≤ |ev q.tail (val z)| := by linarith only [a0, g2, g5]
      have g7 := mul_le_mul_of_nonneg_left g6 (abs_nonneg (val z))
      rw [← abs_mul] at g7
      have a1 : |val z * ev q.tail (val z)| ≤ 2 ^ K * |F (c + val z)| + |val z| * B + r + (q.headD 0).natAbs := by
        rw [← q0, ← abs_of_pos hK1, ← abs_mul,
          show val z * ev q.tail (val z) = 2 ^ K * F (c + val z) - (2 ^ K * F (c + val z) - ev q (val z)) -
            (q.headD 0 : ℤ) by rw [ev_head q]; ring]
        refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
        linarith only [g3]
      linarith only [a1, g7]
    rcases zerU_spec us _ hw (win_le h1 h2) with hz3 | ⟨u', u, e, hk, z1, z2⟩
    · simp only [zerK, Bool.and_eq_true, decide_eq_true_eq] at hz
      obtain ⟨hk2, hk3⟩ := hz
      obtain ⟨f1, f2, k2⟩ := ker_rel f hk2 fz hz3 hg
      refine ⟨f1, f2, fin (e := |val z| * erK K Er) ?_ hlow ?_⟩
      · have t := erK_spec hK (v := (Er : ℝ) / 2 ^ 256) (by rw [abs_of_nonneg (by positivity)])
        rw [abs_of_nonneg (by positivity)] at t
        rw [abs_mul, abs_of_pos hK1]
        have t1 := mul_le_mul_of_nonneg_left k2 hK1.le
        have t2 := mul_le_mul_of_nonneg_left t (abs_nonneg (val z))
        linarith only [t1, t2]
      have hE' := (Nat.cast_le (α := ℝ)).2 hk3
      push_cast at hE'
      have o : 1 ≤ |val z| * 2 ^ n := by rwa [div_le_iff₀ (by positivity)] at hg
      have hA : (0 : ℝ) ≤ (dC K ws q r : ℝ) * X + (q.headD 0).natAbs + r := by positivity
      have p1 := mul_le_mul_of_nonneg_left o hA
      have p2 := mul_le_mul_of_nonneg_left hE' (abs_nonneg (val z))
      push_cast
      linarith only [p1, p2]
    · simp only [zerK', Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
      obtain ⟨f1, f2, k2⟩ := ker_close f hk2 (zB_good hs fz z1 z2) hz1
      refine ⟨f1, f2, fin (erK_spec hK k2) hlow ?_⟩
      have hE' := (Nat.cast_le (α := ℝ)).2 hk3
      push_cast at hE'
      have u0 : (0 : ℝ) < u' := by exact_mod_cast hk1
      have o : (u' : ℝ) ≤ |val z| * 2 ^ C.s := by rwa [div_le_iff₀ (by positivity)] at z2
      have hA : (0 : ℝ) ≤ ((erK K e : ℝ) + dC K ws q r) * X + (q.headD 0).natAbs + r := by positivity
      have p1 := mul_le_mul_of_nonneg_left o hA
      have p2 := mul_le_mul_of_nonneg_left hE' (abs_nonneg (val z))
      refine le_of_mul_le_mul_left ?_ u0
      push_cast
      linarith only [p1, p2]

end Mathri.Special.BesselJ.F64
