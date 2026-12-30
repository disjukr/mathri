/-
The rows of the binary64 `j0`, `j1`, `y0`, `y1` as pairs, before their last addition: `PairOK e m` says that `s + l` is within `e/2^64` of the
function and `|l|` at most `m/2^20`. The rows and the polynomials of their checks are those of `Mathri.Special.BesselJ.F64.Rows`; the bound is absolute, for rows with a
zero and without, and `absQ` checks it; `lSz` checks `l`.
-/
module

public import Mathri.Special.BesselJ.F64.Rows
import Mathri.Special.BesselN.F64.PairErr
import Mathri.Special.F64.PairSum
import Mathri.F64.TwoSum
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Poly Mathri.Special.Ball Mathri.Special.BesselK Mathri.Special.BesselJ Mathri.Special.BesselJ.F64
  FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The pair of the row `i` is within `e/2^64` of `F` between `b.1` and `b.2`, its second word at most `m/2^20`. -/
def PairOK (e m : ℕ) (F : ℝ → ℝ) (T : List (BitVec 64)) (i : ℕ) (b : ℚ × ℚ) : Prop :=
  ∀ (f : Bool) {a : Binary64}, Fin64 a → (b.1 : ℝ) ≤ val a → val a ≤ b.2 →
    Fin64 (rowV f T i a).1 ∧ Fin64 (rowV f T i a).2 ∧ |val (rowV f T i a).1 + val (rowV f T i a).2 - F (val a)| ≤ e / 2 ^ 64 ∧ |val (rowV f T i a).2| ≤ m / 2 ^ 20

/-! ## The size of `l` -/

/-- `w_{i₁} + z·(w_{i₂} + z·…)`. -/
noncomputable def wpol (ws : List ℕ) (z : ℝ) : List ℕ → ℝ
  | [] => 0
  | i :: is => wv (ws.getD i 0) + z * wpol ws z is

/-- A bound of `wpol` for `|z| ≤ Z/2^256`, in units of `2^-256`. -/
def wpolB (ws : List ℕ) (Z : ℕ) : List ℕ → Option ℕ
  | [] => some 0
  | i :: is => match SL.cst (ws.getD i 0), wpolB ws Z is with
    | some a, some r => some (a.m + Z * r / 2 ^ 256 + 1)
    | _, _ => none

private theorem cst_m {w : ℕ} {a : SL.AV} (h : SL.cst w = some a) : Fin64 (SL.word w) ∧ |wv w| * 2 ^ 256 ≤ a.m := by
  have g := SL.cst_good (ρ := 1) w h
  have k := g.2.m
  rw [one_pow, mul_one, SL.S_eq] at k
  exact ⟨g.1, k⟩

private theorem wpolB_ok {ws : List ℕ} {Z : ℕ} {z : ℝ} (hz : |z| * 2 ^ 256 ≤ Z) : ∀ {is : List ℕ} {r : ℕ}, wpolB ws Z is = some r → |wpol ws z is| * 2 ^ 256 ≤ r
  | [], r, h => by simp only [wpolB, Option.some.injEq] at h; subst h; simp [wpol]
  | i :: is, r, h => by
    unfold wpolB at h
    split at h
    swap; · simp at h
    rename_i a t ha ht
    simp only [Option.some.injEq] at h; subst h
    have q := wpolB_ok hz ht
    have p := (cst_m ha).2
    have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
    have k := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := Z * t) (b := 2 ^ 256) (by positivity)).le
    push_cast at k ⊢
    have m := mul_le_mul hz q (by positivity) (Nat.cast_nonneg _)
    have m' : |z| * |wpol ws z is| * 2 ^ 256 ≤ ((Z * t / 2 ^ 256 : ℕ) : ℝ) + 1 := by
      push_cast
      refine le_of_mul_le_mul_right ?_ S0
      linarith only [k, m]
    have a1 := mul_le_mul_of_nonneg_right (abs_add_le (wv (ws.getD i 0)) (z * wpol ws z is)) S0.le
    rw [abs_mul, add_mul] at a1
    rw [wpol]
    push_cast at m'
    linarith only [a1, p, m']

private theorem ng {a M : ℝ} (h : |a| ≤ M) : |-a| ≤ M := by rwa [abs_neg]

/-- `l` is at most `m/2^20`: what the head leaves of the polynomial, its rounding and the errors of `l`. -/
def lSz (Z : ℕ) (ws : List ℕ) (Er m : ℕ) : Bool :=
  match SL.cst (ws.getD 0 0), SL.cst (ws.getD 2 0), wpolB ws Z [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] with
  | some a, some c, some r => decide (a.m ≤ 2 ^ 260 ∧ c.m ≤ 2 ^ 260 ∧ r + Er + 2 ^ 210 ≤ m * 2 ^ 236)
  | _, _, _ => false

theorem lSz_ok (f : Bool) {Z : ℕ} {ws : List ℕ} {Er m : ℕ} (h : lSz Z ws Er m = true) {z : Binary64} (fz : Fin64 z) (hz : |val z| * 2 ^ 256 ≤ Z) (h1 : |val z| ≤ 1)
    (hE : |val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2 - rowT ws (val z)| ≤ Er / 2 ^ 256) : |val (kerV f (wf ws) z).2| ≤ m / 2 ^ 20 := by
  unfold lSz at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i a c r ha hc hr
  obtain ⟨ma, mc, hm⟩ := of_decide_eq_true h
  have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
  have small : ∀ {w : ℕ} {a : SL.AV}, SL.cst w = some a → a.m ≤ 2 ^ 260 → |wv w| ≤ 16 := fun {w a} h hm => by
    have : |wv w| * 2 ^ 256 ≤ 2 ^ 260 := (cst_m h).2.trans (by exact_mod_cast hm)
    exact le_of_mul_le_mul_right (this.trans (le_of_eq (by norm_num))) S0
  have a16 := small ha ma
  have c16 := small hc mc
  have b1 := wpolB_ok hz hr
  have e : wpol ws (val z) [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] = rowT ws (val z) - wv (ws.getD 0 0) - val z * wv (ws.getD 2 0) := by
    simp only [wpol, rowT, rowQ]; ring
  rw [e] at b1
  -- the head
  have p1 : |val z * wv (ws.getD 2 0)| ≤ 16 := (mul_le' h1 c16).trans (by norm_num)
  obtain ⟨fp, -, ep⟩ := op_mul fz (cst_m hc).1 (p1.trans (by norm_num))
  have p2 : |val (z * wf ws 2) - val z * wv (ws.getD 2 0)| ≤ 1 / 2 ^ 48 := ep.trans (by
    refine (add_le_add_left (mul_le_mul_of_nonneg_left p1 (by positivity)) _).trans (by norm_num))
  have p3 : |val (z * wf ws 2)| ≤ 17 := by
    have := tri2 p2 p1; rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  have p4 : |val (wf ws 0) + val (z * wf ws 2)| ≤ 33 := (tri2 a16 p3).trans (by norm_num)
  obtain ⟨-, -, v, -⟩ := t2s_spec (cst_m ha).1 fp (a16.trans (by norm_num)) (p3.trans (by norm_num))
  replace v : val (t2s (wf ws 0) (z * wf ws 2)).1 = Formats.BinaryInterchange.Model.roundAt fmt (val (wf ws 0) + val (z * wf ws 2)) := v
  have r1 := rerr (val (wf ws 0) + val (z * wf ws 2))
  rw [← v] at r1
  have r2 : |val (t2s (wf ws 0) (z * wf ws 2)).1 - (val (wf ws 0) + val (z * wf ws 2))| ≤ 1 / 2 ^ 47 := r1.trans (by
    refine (add_le_add_left (mul_le_mul_of_nonneg_left p4 (by positivity)) _).trans (by norm_num))
  rw [← le_div_iff₀ S0] at b1
  rw [show (t2s (wf ws 0) (z * wf ws 2)).1 = (kerV f (wf ws) z).1 from rfl] at r2
  have t := tri3 (tri2 hE b1) (ng r2) (ng p2)
  rw [show val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2 - rowT ws (val z) + (rowT ws (val z) - wv (ws.getD 0 0) - val z * wv (ws.getD 2 0)) +
    -(val (kerV f (wf ws) z).1 - (val (wf ws 0) + val (z * wf ws 2))) + -(val (z * wf ws 2) - val z * wv (ws.getD 2 0)) = val (kerV f (wf ws) z).2 by
      rw [show val (wf ws 0) = wv (ws.getD 0 0) from rfl]; ring] at t
  refine t.trans ?_
  have hm' : (r : ℝ) + Er + 2 ^ 210 ≤ m * 2 ^ 236 := by exact_mod_cast hm
  rw [show (1 : ℝ) / 2 ^ 47 = 2 ^ 209 / 2 ^ 256 by norm_num, show (1 : ℝ) / 2 ^ 48 = 2 ^ 208 / 2 ^ 256 by norm_num, ← add_div, ← add_div, ← add_div,
    div_le_div_iff₀ S0 (by positivity)]
  linarith only [hm']

/-- The check: `Er` bounds the rounding errors in units of `2^-256`. -/
def absQ (e m Er K : ℕ) (ws : List ℕ) (C : BesselJ.F64.Cell) (q : List ℤ) (B r : ℕ) : Bool :=
  polOK K ws q C.C.s C.C.b C.C.w C.C.E && kerOK (zR C.C.s (C.C.b.natAbs + C.C.w.natAbs)) ws Er && decide (K ≤ 256 ∧ C.C.s ≤ 256) &&
    lSz (zR C.C.s (C.C.b.natAbs + C.C.w.natAbs)).m ws Er m &&
    decide (((erK K Er + dC K ws q r) * 2 ^ C.C.s + (C.C.b.natAbs + C.C.w.natAbs) * (eP K C.C.E + B + 2)) * 2 ^ 64 ≤ e * (2 ^ K * 2 ^ C.C.s))

theorem absQ_ok {F : ℝ → ℝ} {c : ℝ} {e m Er K : ℕ} {ws : List ℕ} {q : List ℤ} {B r : ℕ} {C : BesselJ.F64.Cell}
    (hF : Loc F c K q B r C.C.s C.C.b C.C.w) (h : absQ e m Er K ws C q B r = true) (f : Bool) {z : Binary64} (fz : Fin64 z)
    (h1 : ((C.C.b : ℝ) - C.C.w) / 2 ^ C.C.s ≤ val z) (h2 : val z ≤ ((C.C.b : ℝ) + C.C.w) / 2 ^ C.C.s) :
    Fin64 (kerV f (wf ws) z).1 ∧ Fin64 (kerV f (wf ws) z).2 ∧
      |val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2 - F (c + val z)| ≤ e / 2 ^ 64 ∧ |val (kerV f (wf ws) z).2| ≤ m / 2 ^ 20 := by
  simp only [absQ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, hk⟩, hK, hs⟩, hl⟩, hE⟩ := h
  obtain ⟨hz, k1⟩ := polOK_spec hF hp h1 h2
  have hw := win_le h1 h2
  obtain ⟨f1, f2, k2⟩ := ker_close f hk (zR_good hs fz hw) (hz.trans (by norm_num))
  refine ⟨f1, f2, ?_, lSz_ok f hl fz (by
    have := (zR_good hs fz hw).2.m; rwa [one_pow, mul_one, SL.S_eq] at this) (hz.trans (by norm_num)) k2⟩
  have k3 := erK_spec hK k2
  have hE' := (Nat.cast_le (α := ℝ)).2 hE
  push_cast at k1 hw hE'
  set V := val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2
  set M : ℝ := (C.C.b.natAbs : ℝ) + C.C.w.natAbs
  have hs0 : (0 : ℝ) < 2 ^ C.C.s := by positivity
  have hK1 : (0 : ℝ) < 2 ^ K := by positivity
  have hS : (0 : ℝ) ≤ (eP K C.C.E : ℝ) + B + 2 := by positivity
  have a := abs_add_le (2 ^ K * (V - rowT ws (val z))) (2 ^ K * rowT ws (val z) - 2 ^ K * F (c + val z))
  rw [show 2 ^ K * (V - rowT ws (val z)) + (2 ^ K * rowT ws (val z) - 2 ^ K * F (c + val z)) = 2 ^ K * (V - F (c + val z)) by ring,
    abs_mul, abs_of_pos hK1] at a
  have b := mul_le_mul_of_nonneg_right hw hS
  have b' : M / 2 ^ C.C.s * ((eP K C.C.E : ℝ) + B + 2) * 2 ^ C.C.s = M * ((eP K C.C.E : ℝ) + B + 2) := by field_simp
  have t := mul_le_mul_of_nonneg_right (a.trans (add_le_add k3 (k1.trans (add_le_add le_rfl b)))) hs0.le
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (mul_pos hK1 hs0)
  have t2 := mul_le_mul_of_nonneg_right t (show (0 : ℝ) ≤ 2 ^ 64 by positivity)
  rw [← b'] at hE'
  linarith only [t2, hE']

/-- The check of a row of `f₀` or `f₁`. -/
def pairR (e m Er K : ℕ) (o : Bool) (F : B × B) (T : List (BitVec 64)) (i : ℕ) (b : ℚ × ℚ) (C : BesselJ.F64.Cell) : Bool :=
  force ((rowT16 T i).map Int.ofNat) fun W => match W.map Int.toNat with
    | [] => false
    | wc :: ws => geoOK wc b.1 b.2 C && resOK F C && withQ o F C (absQ e m Er K ws C)

theorem pairR_ok {e m Er K : ℕ} {o : Bool} {F : B × B} {T : List (BitVec 64)} {i : ℕ} {b : ℚ × ℚ} {C : BesselJ.F64.Cell} (h : pairR e m Er K o F T i b C = true)
    {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) (i0 : In K F.1 (f₀ (C.a / 2 ^ C.j))) (i1 : In K F.2 (f₁ (C.a / 2 ^ C.j))) : PairOK e m (fnR o f₀ f₁) T i b := by
  rw [pairR, force_eq, List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id] at h
  intro f a fa h0 h1
  unfold rowV
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i wc ws eq
  rw [eq, List.tail_cons, List.headD_cons]
  rw [Bool.and_eq_true, Bool.and_eq_true, withQ_eq] at h
  obtain ⟨fz, vz, z1, z2, -⟩ := geoOK_spec h.1.1 fa h0 h1
  have g := absQ_ok (solLoc hs o h.1.2 i0 i1) h.2 f fz z1 z2
  rwa [vz, add_sub_cancel] at g

/-- The row `i` of `J_0`, or of `J_1` if `o`. -/
def pairJ (e m Er K N : ℕ) (o : Bool) (T : List (BitVec 64)) (i : ℕ) (C : BesselJ.F64.Cell) : Bool :=
  cenOK N C.a C.j && pairR e m Er K o (cenJ K N C.j C.a) T i (bJ i) C

theorem pairJ_ok {e m Er K N : ℕ} {o : Bool} {T : List (BitVec 64)} {i : ℕ} {C : BesselJ.F64.Cell} (h : pairJ e m Er K N o T i C = true) :
    PairOK e m (jR o.toNat) T i (bJ i) := by
  rw [pairJ, Bool.and_eq_true] at h
  obtain ⟨i0, i1⟩ := cenJ_ok (P := K) h.1
  have := pairR_ok h.2 sol_j i0 i1
  cases o <;> exact this

/-- The row `i` of `Y_0`, or of `Y_1` if `o`; `T2` is a ball of `2/π`. -/
def pairY (e m Er K N Nl : ℕ) (T2 : B) (o : Bool) (T : List (BitVec 64)) (i : ℕ) (C : BesselJ.F64.Cell) : Bool :=
  cenOK N C.a C.j && piOK K T2 && decide (K ≤ 280) &&
    forceN C.a.log2 fun l => decide (2 ^ l ≤ C.a) && decide (C.a ≤ 3 * 2 ^ l) && pairR e m Er K o (cenY K N Nl l C.j C.a (F32.gB K) T2) T i (bY i) C

theorem pairY_ok {e m Er K N Nl : ℕ} {T2 : B} {o : Bool} {T : List (BitVec 64)} {i : ℕ} {C : BesselJ.F64.Cell} (h : pairY e m Er K N Nl T2 o T i C = true) :
    PairOK e m (yR o.toNat) T i (bY i) := by
  simp only [pairY, forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩ := h
  obtain ⟨i0, i1⟩ := cenY_ok (P := K) (Nl := Nl) (F32.gB_ok h4) (piOK_spec h3) h1 h5 h6
  have := pairR_ok h7 sol_y i0 i1
  cases o <;> exact this

end Mathri.Special.BesselN.F64
