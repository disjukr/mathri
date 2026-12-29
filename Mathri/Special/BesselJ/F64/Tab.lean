/-
The rows of the binary64 Bessel functions against balls of the functions at their centers: `solLoc` gives what
`Mathri.Special.BesselJ.F64.regOK` and `zerOK` need of a solution of the differential equation (`near_pol`), and `cellChk` is
the whole check of a row, with and without a zero.
-/
module

public import Mathri.Special.BesselJ.F64.Row
public import Mathri.Special.BesselJ.Row
public import Mathri.Special.F64.LogRow
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Poly Mathri.Special.Ball Mathri.Special.BesselJ Mathri.Special.F64.LogRow FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What the check of a row is given: the center `a/2^j`, the degree `n` of the Taylor polynomial less one and the bound `R` of
its residual; `z` tells whether the row has a zero, and its arguments are multiples of `2^-g`. -/
structure Cell where
  a : ℕ
  j : ℕ
  n : ℕ
  R : ℕ
  C : RC
  us : List (ℕ × ℕ)
  Ez : ℕ
  z : Bool
  g : ℕ

/-- `k` with the polynomial and its errors. -/
def withQ {α : Type} (o : Bool) (F : B × B) (C : Cell) (k : List ℤ → ℕ → ℕ → α) : α :=
  force (tayL C.a C.j C.n F.1.m (-F.2.m)) fun p => force (polF o p) fun q =>
    forceN (max F.1.r F.2.r) fun r => forceN (63 * r + 44 * (C.R / 2 ^ C.j + 1)) fun B => k q B r

/-- Whether the polynomial nearly solves the equation. -/
def resOK (F : B × B) (C : Cell) : Bool :=
  force (tayL C.a C.j C.n F.1.m (-F.2.m)) fun p => supL C.C.s C.C.b C.C.w (resP C.a C.j p) C.R &&
    decide (C.C.b ≤ C.C.w) && decide (-C.C.w ≤ C.C.b) && decide (C.C.b.natAbs + C.C.w.natAbs ≤ 2 ^ C.C.s) &&
    decide (2 ^ C.C.s * 2 ^ C.j ≤ 2 * (C.a * 2 ^ C.C.s + (C.C.b - C.C.w) * 2 ^ C.j))

theorem withQ_eq {α : Type} (o : Bool) (F : B × B) (C : Cell) (k : List ℤ → ℕ → ℕ → α) :
    withQ o F C k = k (polF o (tayL C.a C.j C.n F.1.m (-F.2.m))) (63 * max F.1.r F.2.r + 44 * (C.R / 2 ^ C.j + 1)) (max F.1.r F.2.r) := by
  simp only [withQ, force_eq, forceN_eq]

theorem solLoc {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) {K : ℕ} (o : Bool) {F : B × B} {C : Cell} (h : resOK F C = true)
    (i0 : In K F.1 (f₀ (C.a / 2 ^ C.j))) (i1 : In K F.2 (f₁ (C.a / 2 ^ C.j))) :
    Loc (fnR o f₀ f₁) (C.a / 2 ^ C.j) K (polF o (tayL C.a C.j C.n F.1.m (-F.2.m))) (63 * max F.1.r F.2.r + 44 * (C.R / 2 ^ C.j + 1))
      (max F.1.r F.2.r) C.C.s C.C.b C.C.w := by
  simp only [resOK, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hp : (0 : ℝ) < 2 ^ C.C.s := by positivity
  have hj : (0 : ℝ) < 2 ^ C.j := by positivity
  have h2' : (C.C.b : ℝ) ≤ C.C.w := by exact_mod_cast h2
  have h3' : -(C.C.w : ℝ) ≤ C.C.b := by exact_mod_cast h3
  have h4' : ((C.C.b.natAbs + C.C.w.natAbs : ℕ) : ℝ) ≤ 2 ^ C.C.s := by exact_mod_cast h4
  have h5' : (2 : ℝ) ^ C.C.s * 2 ^ C.j ≤ 2 * (C.a * 2 ^ C.C.s + (C.C.b - C.C.w) * 2 ^ C.j) := by exact_mod_cast h5
  have a1 : -1 ≤ ((C.C.b : ℝ) - C.C.w) / 2 ^ C.C.s ∧ ((C.C.b : ℝ) + C.C.w) / 2 ^ C.C.s ≤ 1 := by
    push_cast [Nat.cast_natAbs] at h4'
    rw [le_div_iff₀ hp, div_le_one hp]
    constructor <;> linarith only [h4', neg_abs_le (C.C.b : ℝ), le_abs_self (C.C.b : ℝ), le_abs_self (C.C.w : ℝ)]
  intro z z1 z2
  obtain ⟨n1, n2⟩ := near_pol hs o (F₀ := F.1) (F₁ := F.2) (n := C.n) (R := C.R) (s := C.C.s) (b := C.C.b) (w := C.C.w) a1.1
    (div_nonpos_of_nonpos_of_nonneg (by linarith only [h2']) hp.le) a1.2 (div_nonneg (by linarith only [h3']) hp.le)
    (by rw [div_add_div _ _ hj.ne' hp.ne', div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [h5'])
    i0 i1 (fun t t1 t2 => supL_spec h1 t1 t2) le_rfl le_rfl ⟨z1, z2⟩
  rw [ev_head]
  set q := polF o (tayL C.a C.j C.n F.1.m (-F.2.m))
  rw [show ∀ G g : ℝ, G - (q.headD 0 + z * ev q.tail z) = (g - q.headD 0) + (G - g - z * ev q.tail z) from fun G g => by ring]
  exact (abs_add_le _ _).trans (add_le_add n2 n1)

/-- The function is at most `2^10` on the row. -/
def sizeOK (K : ℕ) (C : Cell) (q : List ℤ) (B r : ℕ) : Bool :=
  forceN (C.C.s - (C.C.b.natAbs + C.C.w.natAbs).log2 - 1) fun k =>
    decide ((C.C.b.natAbs + C.C.w.natAbs) * 2 ^ k ≤ 2 ^ C.C.s) && decide (ab k q + r + B ≤ 2 ^ K * 2 ^ 10)

/-- The checks of the row with the words `ws` after its center, from the polynomial `q` and its errors. -/
def rowQC (nc : Bool) (K : ℕ) (ws : List ℕ) (C : Cell) (q : List ℤ) (B r : ℕ) : Bool :=
  sizeOK K C q B r && decide (C.C.b.natAbs + C.C.w.natAbs ≤ 2 ^ C.C.s) &&
    (if C.z then zerOK nc (2 ^ 54) K ws q B r C.C C.us C.g C.Ez else regOK K ws q B r C.C)

/-- The check of the row with the words `ws` after its center. -/
def cellChk (K : ℕ) (o : Bool) (F : B × B) (ws : List ℕ) (C : Cell) : Bool :=
  resOK F C && withQ o F C (rowQC false K ws C)

/-- What a row gives between `l` and `u`: the pair near the function, `1/2^g` the least distance from `c` but 0;
nothing at `c` with `nc`. -/
def RowS (nc : Bool) (F : ℝ → ℝ) (c : ℝ) (ws : List ℕ) (l u : ℝ) (g : ℕ) : Prop :=
  ∀ (f : Bool) {z : Binary64}, Fin64 z → l ≤ val z → val z ≤ u → ((val z = 0 ∧ nc = false) ∨ 1 / 2 ^ g ≤ |val z|) →
    Fin64 (kerV f (wf ws) z).1 ∧ Fin64 (kerV f (wf ws) z).2 ∧ |F (c + val z)| ≤ 2 ^ 10 ∧
      ((|val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2 - F (c + val z)| ≤ 1 / 2 ^ 54 * |F (c + val z)|) ∨
        ∃ k : ℕ, |val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2 - F (c + val z)| ≤ 1 / 2 ^ (k + 53) ∧ 1 / 2 ^ k ≤ |F (c + val z)|)

theorem Loc.le {F : ℝ → ℝ} {c : ℝ} {K : ℕ} {q : List ℤ} {B r : ℕ} {C : Cell} (hF : Loc F c K q B r C.C.s C.C.b C.C.w)
    (h : sizeOK K C q B r = true) {z : ℝ} (h1 : ((C.C.b : ℝ) - C.C.w) / 2 ^ C.C.s ≤ z) (h2 : z ≤ ((C.C.b : ℝ) + C.C.w) / 2 ^ C.C.s)
    (hz : |z| ≤ 1) : |F (c + z)| ≤ 2 ^ 10 := by
  rw [sizeOK, forceN_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨h0, h⟩ := h
  generalize C.C.s - (C.C.b.natAbs + C.C.w.natAbs).log2 - 1 = k at h0 h
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have h' : (ab k q : ℝ) + r + B ≤ 2 ^ K * 2 ^ 10 := by exact_mod_cast h
  have hk : |z| ≤ 1 / 2 ^ k := (win_le h1 h2).trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast h0)
  have a := abs_sub_abs_le_abs_sub (2 ^ K * F (c + z)) (ev q z)
  rw [abs_mul, abs_of_pos hK] at a
  have b' := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) B) hz
  refine le_of_mul_le_mul_left ?_ hK
  linarith only [a, b', h', hF z h1 h2, ab_spec hk q]

theorem rowS_of {nc : Bool} {F : ℝ → ℝ} {c : ℝ} {K : ℕ} {ws : List ℕ} {q : List ℤ} {B r : ℕ} {C : Cell}
    (hF : Loc F c K q B r C.C.s C.C.b C.C.w) (h : rowQC nc K ws C q B r = true) :
    RowS nc F c ws (((C.C.b : ℝ) - C.C.w) / 2 ^ C.C.s) (((C.C.b : ℝ) + C.C.w) / 2 ^ C.C.s) C.g := by
  rw [rowQC, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hw⟩, h⟩ := h
  intro f z' fz h1 h2 hn
  have hz : |val z'| ≤ 1 := (win_le h1 h2).trans (div_le_one_of_le₀ (by exact_mod_cast hw) (by positivity))
  have hV := hF.le hb h1 h2 hz
  by_cases z0 : C.z = true
  · rw [ite_eq_left z0] at h
    obtain ⟨f1, f2, e⟩ := zerOK_spec f (by positivity) hF h fz h1 h2 hn
    exact ⟨f1, f2, hV, .inl (by rw [Nat.cast_pow, Nat.cast_ofNat] at e; exact e)⟩
  · rw [ite_eq_right z0] at h
    obtain ⟨f1, f2, e, l⟩ := regOK_spec f hF h fz h1 h2
    exact ⟨f1, f2, hV, .inr ⟨C.C.k, e, l⟩⟩

/-- `rowQC` with the error at most `|F|/X`. -/
def rowXC (nc : Bool) (X K : ℕ) (ws : List ℕ) (C : Cell) (q : List ℤ) (B r : ℕ) : Bool :=
  sizeOK K C q B r && decide (C.C.b.natAbs + C.C.w.natAbs ≤ 2 ^ C.C.s) &&
    (if C.z then zerOK nc X K ws q B r C.C C.us C.g C.Ez else regX X K ws q B r C.C)

theorem rowX_of {nc : Bool} {F : ℝ → ℝ} {c : ℝ} {X K : ℕ} {ws : List ℕ} {q : List ℤ} {B r : ℕ} {C : Cell} (hX : 0 < X)
    (hF : Loc F c K q B r C.C.s C.C.b C.C.w) (h : rowXC nc X K ws C q B r = true) (f : Bool) {z : Binary64} (fz : Fin64 z)
    (h1 : ((C.C.b : ℝ) - C.C.w) / 2 ^ C.C.s ≤ val z) (h2 : val z ≤ ((C.C.b : ℝ) + C.C.w) / 2 ^ C.C.s)
    (hn : (val z = 0 ∧ nc = false) ∨ 1 / 2 ^ C.g ≤ |val z|) :
    Fin64 (kerV f (wf ws) z).1 ∧ Fin64 (kerV f (wf ws) z).2 ∧ |F (c + val z)| ≤ 2 ^ 10 ∧
      |val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2 - F (c + val z)| ≤ 1 / X * |F (c + val z)| := by
  rw [rowXC, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hw⟩, h⟩ := h
  have hz : |val z| ≤ 1 := (win_le h1 h2).trans (div_le_one_of_le₀ (by exact_mod_cast hw) (by positivity))
  have hV := hF.le hb h1 h2 hz
  by_cases z0 : C.z = true
  · rw [ite_eq_left z0] at h
    obtain ⟨f1, f2, e⟩ := zerOK_spec f hX hF h fz h1 h2 hn
    exact ⟨f1, f2, hV, e⟩
  · rw [ite_eq_right z0] at h
    obtain ⟨f1, f2, e⟩ := regX_spec f hX hF h fz h1 h2
    exact ⟨f1, f2, hV, e⟩

theorem cellChk_ok {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) {K : ℕ} {o : Bool} {F : B × B} {ws : List ℕ} {C : Cell}
    (h : cellChk K o F ws C = true) (i0 : In K F.1 (f₀ (C.a / 2 ^ C.j))) (i1 : In K F.2 (f₁ (C.a / 2 ^ C.j))) :
    RowS false (fnR o f₀ f₁) (C.a / 2 ^ C.j) ws (((C.C.b : ℝ) - C.C.w) / 2 ^ C.C.s) (((C.C.b : ℝ) + C.C.w) / 2 ^ C.C.s) C.g := by
  rw [cellChk, Bool.and_eq_true, withQ_eq] at h
  exact rowS_of (solLoc hs o h.1 i0 i1) h.2

/-- **The value of a row.** -/
theorem RowS.ulp {nc : Bool} {F : ℝ → ℝ} {c l u : ℝ} {ws : List ℕ} {g : ℕ} (h : RowS nc F c ws l u g) (f : Bool) {z : Binary64} (fz : Fin64 z)
    (h1 : l ≤ val z) (h2 : val z ≤ u) (hn : (val z = 0 ∧ nc = false) ∨ 1 / 2 ^ g ≤ |val z|) :
    Fin64 ((kerV f (wf ws) z).1 + (kerV f (wf ws) z).2) ∧ |val ((kerV f (wf ws) z).1 + (kerV f (wf ws) z).2) - F (c + val z)| ≤ ulp (F (c + val z)) := by
  obtain ⟨f1, f2, hV, e | ⟨k, e, lo⟩⟩ := h f fz h1 h2 hn
  · exact LogRow.sum_ulp f1 f2 e (hV.trans (by norm_num))
  · exact sum_near f1 f2 e lo (hV.trans (by norm_num))

/-! ## The argument -/

/-- What a row needs of its center and its arguments, between `lo` and `hi`: `z` is exact, a multiple of `2^-g`. -/
def geoOK (wc : ℕ) (lo hi : ℚ) (C : Cell) : Bool :=
  decodes wc ((C.a : ℚ) / 2 ^ C.j) && decide (2 ^ 52 ≤ lo * 2 ^ C.g ∧ 2 ^ 52 * 2 ^ C.j ≤ C.a * 2 ^ C.g) && decide (C.g ≤ 1000) &&
    decide (((C.C.b.natAbs + C.C.w.natAbs) * 2 ^ C.g ≤ 2 ^ 53 * 2 ^ C.C.s)) && decide (C.C.b.natAbs + C.C.w.natAbs ≤ 2 ^ C.C.s) &&
    decide (((C.C.b - C.C.w : ℤ) : ℚ) / 2 ^ C.C.s ≤ lo - C.a / 2 ^ C.j) && decide (hi - C.a / 2 ^ C.j ≤ ((C.C.b + C.C.w : ℤ) : ℚ) / 2 ^ C.C.s)

/-- A binary64 from `2^52/2^g` up is a multiple of `2^-g`. -/
theorem mult_of {x : Binary64} (fx : Fin64 x) {g : ℕ} (h : 2 ^ 52 ≤ val x * 2 ^ g) : ∃ n : ℤ, val x * 2 ^ g = n := by
  have p : (0 : ℝ) < 2 ^ g := by positivity
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) (52 - g) (by
    rw [abs_of_pos (pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h) p.le), zpow_sub₀ (by norm_num), zpow_natCast, div_le_iff₀ p]
    exact h)
  refine ⟨n, ?_⟩
  rw [hn, show (52 - (g : ℤ) - 52) = -(g : ℤ) by ring, zpow_neg, zpow_natCast]; field_simp

theorem geoOK_spec {wc : ℕ} {lo hi : ℚ} {C : Cell} (h : geoOK wc lo hi C = true) {x : Binary64} (fx : Fin64 x) (h0 : (lo : ℝ) ≤ val x)
    (h1 : val x ≤ hi) : let z := x - SL.word wc
    Fin64 z ∧ val z = val x - C.a / 2 ^ C.j ∧ ((C.C.b : ℝ) - C.C.w) / 2 ^ C.C.s ≤ val z ∧ val z ≤ ((C.C.b : ℝ) + C.C.w) / 2 ^ C.C.s ∧
      (val z = 0 ∨ 1 / 2 ^ C.g ≤ |val z|) := by
  intro z
  simp only [geoOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, g1, g2⟩, g3⟩, hw⟩, hw1⟩, l1⟩, l2⟩ := h
  obtain ⟨fc, vc⟩ := of_decodes hc
  have l1' := (Rat.cast_le (K := ℝ)).2 l1
  have l2' := (Rat.cast_le (K := ℝ)).2 l2
  have g1' := (Rat.cast_le (K := ℝ)).2 g1
  have g2' : (2 : ℝ) ^ 52 * 2 ^ C.j ≤ C.a * 2 ^ C.g := by exact_mod_cast g2
  push_cast at l1' l2' g1'
  have p : (0 : ℝ) < 2 ^ C.g := by positivity
  have pj : (0 : ℝ) < 2 ^ C.j := by positivity
  have b1 : ((C.C.b : ℝ) - C.C.w) / 2 ^ C.C.s ≤ val x - C.a / 2 ^ C.j := l1'.trans (by linarith only [h0])
  have b2 : val x - C.a / 2 ^ C.j ≤ ((C.C.b : ℝ) + C.C.w) / 2 ^ C.C.s := le_trans (by linarith only [h1]) l2'
  have vc' : val (SL.word wc) = C.a / 2 ^ C.j := by
    show val (ExecFloat.Binary.ofNatBits wc : Binary64) = _
    rw [vc]; push_cast; rfl
  obtain ⟨n, hn⟩ := mult_of fx (g1'.trans (mul_le_mul_of_nonneg_right h0 p.le))
  obtain ⟨m, hm⟩ := mult_of (x := SL.word wc) fc (by
    rw [vc', div_mul_eq_mul_div, le_div_iff₀ pj]; exact g2')
  have hd : (val x - val (SL.word wc)) * 2 ^ C.g = ((n - m : ℤ) : ℝ) := by rw [sub_mul, hn, hm]; push_cast; ring
  have hb := win_le b1 b2
  have hw' : (((C.C.b.natAbs + C.C.w.natAbs : ℕ) : ℝ)) * 2 ^ C.g ≤ 2 ^ 53 * 2 ^ C.C.s := by exact_mod_cast hw
  have hnm : |((n - m : ℤ) : ℝ)| ≤ 2 ^ 53 := by
    rw [← hd, abs_mul, abs_of_pos p, vc']
    refine (mul_le_mul_of_nonneg_right hb p.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; exact hw'
  have e : val x - val (SL.word wc) = ((n - m : ℤ) : ℝ) * 2 ^ (-(C.g : ℤ)) := by
    rw [← hd, zpow_neg, zpow_natCast]; field_simp
  have hg : OnGrid (val x - val (SL.word wc)) := by
    rw [e]; exact onGrid_of_int_le _ _ (by exact_mod_cast hnm) (by omega)
  obtain ⟨fz, vz⟩ := sub_ex fx fc hg (by
    rw [vc']; refine hb.trans ((div_le_one_of_le₀ (by exact_mod_cast hw1) (by positivity)).trans (by norm_num)))
  rw [vc'] at vz
  refine ⟨fz, vz, by rw [vz]; exact b1, by rw [vz]; exact b2, ?_⟩
  by_cases h0 : n - m = 0
  · left; rw [vz, ← vc', e, h0]; simp
  · right
    rw [vz, ← vc', e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-(C.g : ℤ))), zpow_neg, zpow_natCast, one_div]
    have : (1 : ℝ) ≤ |((n - m : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    exact le_mul_of_one_le_left (by positivity) this

end Mathri.Special.BesselJ.F64
