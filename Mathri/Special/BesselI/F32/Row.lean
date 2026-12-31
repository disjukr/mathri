/-
A row of the tables of the binary32 modified Bessel functions: a center `c` and 7 coefficients of a polynomial in
`x - c`, evaluated in binary64 by Estrin's scheme (`rowV`, `rowIR`), with FMA or without. The row is given by the top
bits of `x + δ` (`rowIx`, `rowIx_spec`), 8 rows a binade. `cellOK` checks a row against what is known of the function
about `c` (`Mathri.Special.F64.TayRow.Tay`); then it is within `2^-27` relatively, in every rounding mode (`cell_specM`,
`rowVM`; `cell_spec` in round-to-nearest).
-/
module

public import Mathri.Special.F64.TayRow
public import Mathri.Special.Real.PolyIv
public import Mathri.Special.RiemannZeta.F32.Row
public import Mathri.Log2.Table
public import Mathri.F64.Mode
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.BesselI.F32

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Erf Mathri.Poly Mathri.Special.F64.TayRow Mathri.Special.F64.LogRow
  Mathri.Special.RiemannZeta FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The table's entry `r + k`. -/
def rwF (T : List (BitVec 64)) (r : BitVec 32) (k : ℕ) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD ((r + BitVec.ofNat 32 k).toNat % T.length) 0).toNat

/-- The start of the row of `y`, by its top 15 bits less those of the first row. -/
def rowIx (base : ℕ) (y : Binary64) : BitVec 32 :=
  (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) >>> 49).setWidth 32 - BitVec.ofNat 32 base) <<< 3

/-- `z`, `z²`, `z⁴`. -/
def pw3 (z : Binary64) : ℕ → Binary64
  | 0 => z
  | 1 => z * z
  | _ => z * z * (z * z)

/-- The polynomial of the row `r` at `x - c`. -/
def rowV (fma : Bool) (T : List (BitVec 64)) (r : BitVec 32) (x : Binary64) : Binary64 :=
  est .nearest fma (pw3 (x - rwF T r 0)) 3 ((List.range 7).map fun k => rwF T r (k + 1))

/-- `pw3` in the mode `m`. -/
def pw3M (m : Mode) (z : Binary64) : ℕ → Binary64
  | 0 => z
  | 1 => mul64M m z z
  | _ => mul64M m (mul64M m z z) (mul64M m z z)

/-- `rowV` in the mode `m`. -/
def rowVM (m : Mode) (fma : Bool) (T : List (BitVec 64)) (r : BitVec 32) (x : Binary64) : Binary64 :=
  est m fma (pw3M m (sub64M m x (rwF T r 0))) 3 ((List.range 7).map fun k => rwF T r (k + 1))

theorem pw3M_nearest : pw3M .nearest = pw3 := by
  funext z j
  rcases j with _ | _ | j <;> rfl

theorem rowVM_nearest (fma : Bool) (T : List (BitVec 64)) (r : BitVec 32) (x : Binary64) :
    rowVM .nearest fma T r x = rowV fma T r x := by
  unfold rowVM rowV; rw [pw3M_nearest]; rfl

/-- `rwF` at the variable `r`. -/
def rwIR (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32) (k : ℕ) : Exp Γ .f64 :=
  .ofBits64 (.table nm T (.iadd r (.word (BitVec.ofNat 32 k))))

/-- The powers at the variables `[z4, z2, z, …]`. -/
def pw3IR {Γ : List Ty} : ℕ → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64
  | 0 => v# 2
  | 1 => v# 1
  | _ => v# 0

/-- `rowIx` of the value of `y`. -/
def rowIxIR (base : ℕ) {Γ : List Ty} (y : Exp Γ .f64) : Exp Γ .u32 :=
  .shl (.isub (.trunc (.shr (.bits64 y) 49)) (.word (BitVec.ofNat 32 base))) 3

/-- `rowV`, on `[r, x, …]`. -/
def rowIR (nm : String) (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .let_ "z" (.sub64 (v# 1) (rwIR nm T (v# 0) 0)) <|
  .let_ "z2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z4" (.mul64 (v# 0) (v# 0)) <|
  estIR fma pw3IR 3 ((List.range 7).map fun k => rwIR nm T (v# 3) (k + 1))

theorem rowIxIR_evalM (m : Mode) (base : ℕ) {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ) (rd : ℕ → Binary32) :
    (rowIxIR base y).evalM m rd ρ = rowIx base (y.evalM m rd ρ) := by
  simp only [rowIxIR, Exp.evalM]; rfl

theorem rowIxIR_eval (base : ℕ) {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ) (rd : ℕ → Binary32) :
    (rowIxIR base y).evalM .nearest rd ρ = rowIx base (y.evalM .nearest rd ρ) :=
  rowIxIR_evalM _ _ _ _ _

theorem rowIR_evalM (m : Mode) (nm : String) (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} (r : BitVec 32)
    (x : Binary64) (ρ : Env Γ) (rd : ℕ → Binary32) :
    (rowIR nm fma T).evalM m rd (.cons r (.cons x ρ)) = rowVM m fma T r x := by
  simp only [rowIR, Exp.evalM, Env.get, estIR_evalM, List.map_map]
  unfold rowVM
  congr 1
  funext j
  rcases j with _ | _ | j <;> rfl

theorem rowIR_eval (nm : String) (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} (r : BitVec 32) (x : Binary64)
    (ρ : Env Γ) (rd : ℕ → Binary32) :
    (rowIR nm fma T).evalM .nearest rd (.cons r (.cons x ρ)) = rowV fma T r x :=
  (rowIR_evalM _ _ _ _ _ _ _ _).trans (rowVM_nearest _ _ _ _)

/-! ## The powers -/

theorem pw3M_ok (m : Mode) {z : Binary64} {h : ℝ} (fz : Fin64 z) (hz : |val z| ≤ 1) (hh : |h| ≤ 1) (e : |val z - h| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 200) :
    ∀ j < 3, Fin64 (pw3M m z j) ∧ |val (pw3M m z j)| ≤ 1 ∧ |val (pw3M m z j) - h ^ 2 ^ j| ≤ 1 / 2 ^ 49 := by
  have step : ∀ {a : Binary64} {g ε : ℝ}, Fin64 a → |val a| ≤ 1 → |g| ≤ 1 → |val a - g| ≤ ε →
      Fin64 (mul64M m a a) ∧ |val (mul64M m a a)| ≤ 1 ∧
        |val (mul64M m a a) - g ^ 2| ≤ 2 * ε + 1 / 2 ^ 52 + 1 / 2 ^ 200 := by
    intro a g ε fa ha hg he
    have h1 : |val a * val a| ≤ 1 := by rw [abs_mul]; have := mul_le_mul ha ha (abs_nonneg _) zero_le_one; rwa [one_mul] at this
    obtain ⟨f, v⟩ := mulM_spec m fa fa (h1.trans (by norm_num))
    refine ⟨f, ?_, ?_⟩
    · obtain ⟨b1, b2⟩ := abs_le.1 h1
      rw [v, abs_le]
      exact roundAtM_between m (by simpa using onGrid_int (-1) (by norm_num)) onGrid_one b1 b2
    · have r := roundAtM_err m (val a * val a)
      rw [← v] at r
      have h2 : |val a * val a - g ^ 2| ≤ 2 * ε := by
        rw [show val a * val a - g ^ 2 = (val a - g) * (val a + g) by ring, abs_mul]
        have h3 : |val a + g| ≤ 2 := (abs_add_le _ _).trans (by linarith only [ha, hg])
        have := mul_le_mul he h3 (abs_nonneg _) ((abs_nonneg _).trans he)
        linarith only [this]
      have t := abs_sub_le (val (mul64M m a a)) (val a * val a) (g ^ 2)
      have hu : u = 1 / 2 ^ 53 := u_val
      rw [hu] at r
      have : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
      linarith only [r, h1, h2, t, this]
  obtain ⟨f1, a1, e1⟩ := step fz hz hh e
  have hg : |h ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hh
  obtain ⟨f2, a2, e2⟩ := step f1 a1 hg e1
  intro j hj
  rcases j with _ | _ | _ | j
  · exact ⟨fz, hz, by rw [show h ^ 2 ^ 0 = h by ring]; exact e.trans (by norm_num)⟩
  · exact ⟨f1, a1, e1.trans (by norm_num)⟩
  · refine ⟨f2, a2, ?_⟩
    rw [show h ^ 2 ^ (0 + 1 + 1) = (h ^ 2) ^ 2 by ring]
    exact e2.trans (by norm_num)
  · omega

theorem pw3_ok {z : Binary64} {h : ℝ} (fz : Fin64 z) (hz : |val z| ≤ 1) (hh : |h| ≤ 1) (e : |val z - h| ≤ 1 / 2 ^ 52) :
    ∀ j < 3, Fin64 (pw3 z j) ∧ |val (pw3 z j)| ≤ 1 ∧ |val (pw3 z j) - h ^ 2 ^ j| ≤ 1 / 2 ^ 49 := by
  rw [← pw3M_nearest]
  exact pw3M_ok .nearest fz hz hh (e.trans (le_add_of_nonneg_right (by positivity)))

/-! ## The row -/

private theorem ix_arith {base n : ℕ} (n0 : base ≤ n) (n1 : n < 16376) :
    (2 ^ 32 - base + n) % 2 ^ 32 * 2 ^ 3 % 2 ^ 32 = 8 * (n - base) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le n0
  have e : 2 ^ 32 - base + (base + d) = d + 2 ^ 32 := by
    have : base ≤ 2 ^ 32 := (show base ≤ 16376 by omega).trans (by norm_num)
    rw [← Nat.add_assoc, Nat.sub_add_cancel this, Nat.add_comm]
  have hd : d < 2 ^ 32 := (show d < 16376 by omega).trans (by norm_num)
  have h2 : d * 2 ^ 3 < 2 ^ 32 := (show d * 2 ^ 3 < 131008 by omega).trans (by norm_num)
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt h2, Nat.add_sub_cancel_left]; omega

/-- The top bits of a number between those of the first row and those of the end. -/
theorem rowIx_spec {base N : ℕ} (h1 : 8 ≤ base) (hN : base + N ≤ 16376) {y : Binary64} (fy : Fin64 y) (hy : 0 < val y)
    (h0 : base * 2 ^ 49 ≤ ExecFloat.Binary.toNatBits y) (h2 : ExecFloat.Binary.toNatBits y < (base + N) * 2 ^ 49) :
    ∃ j < N, (rowIx base y).toNat = 8 * j ∧ wordAbs ((base + j) * 2 ^ 49) ≤ val y ∧
      val y ≤ wordAbs ((base + j + 1) * 2 ^ 49) := by
  set w := ExecFloat.Binary.toNatBits y with hw
  have hn := Nat.div_add_mod w (2 ^ 49)
  have hr := Nat.mod_lt w (by norm_num : 0 < 2 ^ 49)
  set n := w / 2 ^ 49
  have n0 : base ≤ n := by omega
  have n1 : n < base + N := by omega
  have hs : w < 2 ^ 63 := by omega
  have hb52 : 2 ^ 52 ≤ base * 2 ^ 49 := by
    calc 2 ^ 52 = 8 * 2 ^ 49 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  refine ⟨n - base, by omega, ?_, ?_, ?_⟩
  · have e1 : (((BitVec.ofNat 64 w) >>> 49).setWidth 32).toNat = n := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega : w < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    clear hb52 hn hr h0 h2
    unfold rowIx
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, ← hw, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
      Nat.shiftLeft_eq]
    exact ix_arith n0 (n1.trans_le hN)
  · rw [Nat.add_sub_cancel' n0]
    have hc : 2 ^ 52 ≤ n * 2 ^ 49 := hb52.trans (Nat.mul_le_mul_right _ n0)
    have := word_ge fy hc (by rw [← hw, Nat.mod_eq_of_lt hs]; omega)
    rwa [abs_of_pos hy] at this
  · rw [Nat.add_sub_cancel' n0]
    have hc : 2 ^ 52 ≤ (n + 1) * 2 ^ 49 := hb52.trans (Nat.mul_le_mul_right _ (Nat.le_succ_of_le n0))
    obtain ⟨d, -, -⟩ := word_cmp fy hc
    rw [← hw, Nat.mod_eq_of_lt hs, abs_of_pos hy] at d
    exact (d ((Nat.div_lt_iff_lt_mul (by norm_num)).1 (Nat.lt_succ_self _))).le

/-- The `k`-th word of the row `j`. -/
def wd (T : List (BitVec 64)) (j k : ℕ) : ℕ := (T.getD (8 * j + k) 0).toNat

/-- The check of the row `j`, for `x + δ` between the ends of its interval, `c = a/2^t`, `|x - c| ≤ 2^-q`. -/
def cellOK (T : List (BitVec 64)) (base δ j a t q E : ℕ) (C : F64.TayRow.RowC) : Bool :=
  force (((List.range 7).map fun k => wd T j (k + 1)).map (wz 120)) fun P =>
    wordsOK 120 ((List.range 7).map fun k => wd T j (k + 1)) P && decodes (wd T j 0) (mkRat a (2 ^ t)) &&
    decide (l1 P ≤ 2 ^ 134) &&
    supIv C.s C.u C.v (add P (smul (-1) (C.y :: smul (2 ^ 20) C.S))) E &&
    decide (C.b * 2 ^ q ≤ 2 ^ C.s) && decide (C.u + C.v ≤ C.b) && decide (C.v - C.u ≤ C.b) &&
    decide (mkRat a (2 ^ t) + mkRat (C.u - C.v) (2 ^ C.s) + δ ≤ wordAbsQ ((base + j) * 2 ^ 49)) &&
    decide (wordAbsQ ((base + j + 1) * 2 ^ 49) ≤ mkRat a (2 ^ t) + mkRat (C.u + C.v) (2 ^ C.s) + δ) &&
    decide (((2 ^ 62 + E + l1 P / 2 ^ 46 + 2 : ℕ) * 2 ^ 27 + E + 2 ^ 62 + ab q (0 :: P.tail) : ℕ) ≤ P.headD 0)

theorem mkRat_real (a : ℤ) (t : ℕ) : ((mkRat a (2 ^ t) : ℚ) : ℝ) = a / 2 ^ t := by
  rw [Rat.mkRat_eq_div]; push_cast; rfl

theorem ev_head (P : List ℤ) (h : ℝ) : ev P h = (P.headD 0 : ℤ) + ev (0 :: P.tail) h := by
  cases P with
  | nil => simp [ev]
  | cons a P => simp [ev]

/-- The errors together, in units of `2^-120`. -/
private theorem total {V Y e y s p0 t E D A L : ℝ} (hV : |V - e| ≤ D + 1) (hS : |e - y - s| ≤ E)
    (hY : |Y - y - s| ≤ 2 ^ 62) (he : e = p0 + t) (ht : |t| ≤ A) (hl : |e| ≤ L) (hL : L ≤ 2 ^ 134) (hE0 : 0 ≤ E) (hD0 : 0 ≤ D)
    (hE : (2 ^ 62 + E + D + 2) * 2 ^ 27 + E + 2 ^ 62 + A ≤ p0) :
    |V - Y| ≤ 1 / 2 ^ 27 * Y ∧ 2 ^ 89 ≤ Y ∧ Y ≤ 2 ^ 136 := by
  obtain ⟨a1, a2⟩ := abs_le.1 hV
  obtain ⟨b1, b2⟩ := abs_le.1 hS
  obtain ⟨c1, c2⟩ := abs_le.1 hY
  obtain ⟨d1, d2⟩ := abs_le.1 ht
  obtain ⟨f1, f2⟩ := abs_le.1 hl
  have k : (2 ^ 62 + E + D + 2) * 2 ^ 27 ≤ Y := by linarith only [b1, c1, d1, he, hE, b2, c2]
  norm_num at k hL c1 c2 ⊢
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith only [k, a1, a2, b1, b2, c1, c2]
  · linarith only [k, a1, a2, b1, b2, c1, c2]
  · linarith only [k, hE0, hD0]
  · linarith only [k, hE0, hD0, f2, hL, b1, b2, c1, c2]

/-- **A row**: the scheme within `2^-27` relatively of `F`, which is between `2^-31` and `2^16`. -/
theorem cell_specM (m : Mode) {T : List (BitVec 64)} (hT : T.length = 512) {base δ j a t q E : ℕ} {C : F64.TayRow.RowC} (hj : j < 64)
    (h : cellOK T base δ j a t q E C = true) {F : ℝ → ℝ} (hF : Tay F ((a : ℝ) / 2 ^ t) C) {r : BitVec 32}
    (hr : r.toNat = 8 * j) {x : Binary64} (fx : Fin64 x) (h0 : wordAbs ((base + j) * 2 ^ 49) ≤ val x + δ)
    (h1 : val x + δ ≤ wordAbs ((base + j + 1) * 2 ^ 49)) (fma : Bool) :
    Fin64 (rowVM m fma T r x) ∧ |val (rowVM m fma T r x) - F (val x)| ≤ 1 / 2 ^ 27 * F (val x) ∧
      1 / 2 ^ 31 ≤ F (val x) ∧ F (val x) ≤ 2 ^ 16 := by
  simp only [cellOK, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hW, hc⟩, hl⟩, hS⟩, hb⟩, b1⟩, b2⟩, g0⟩, g1⟩, hE⟩ := h
  -- the words
  have hrw : ∀ k < 8, rwF T r k = ExecFloat.Binary.ofNatBits (wd T j k) := fun k hk => by
    unfold rwF wd
    rw [hT, BitVec.toNat_add, hr, BitVec.toNat_ofNat, show (8 * j + k % 2 ^ 32) % 2 ^ 32 % 512 = 8 * j + k by omega]
  have hls : ((List.range 7).map fun k => rwF T r (k + 1)) = fls ((List.range 7).map fun k => wd T j (k + 1)) := by
    unfold fls; rw [List.map_map]
    exact List.map_congr_left fun k hk => hrw (k + 1) (by have := List.mem_range.1 hk; omega)
  obtain ⟨fc, vc⟩ := of_decodes hc
  rw [mkRat_real, Int.cast_natCast] at vc
  rw [← hrw 0 (by norm_num)] at fc vc
  set P := ((List.range 7).map fun k => wd T j (k + 1)).map (wz 120)
  obtain ⟨w1, w2, w3⟩ := wordsOK_spec hW
  -- the argument
  have g0' := (Rat.cast_le (K := ℝ)).2 g0
  have g1' := (Rat.cast_le (K := ℝ)).2 g1
  rw [← wordAbs_eq] at g0' g1'
  simp only [Rat.cast_add, Rat.cast_natCast, mkRat_real, Int.cast_sub, Int.cast_add, Int.cast_natCast] at g0' g1'
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  set h := val x - (a : ℝ) / 2 ^ t with hh
  have z0 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ h := by
    rw [hh, le_sub_iff_add_le']; exact le_of_add_le_add_right (g0'.trans h0)
  have z1 : h ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s := by
    rw [hh, sub_le_iff_le_add']; exact le_of_add_le_add_right (h1.trans g1')
  have hhb : |h| ≤ (C.b : ℝ) / 2 ^ C.s := by
    have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
    have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
    rw [abs_le, ← neg_div]
    exact ⟨(div_le_div_of_nonneg_right (by linarith only [b2']) hs.le).trans z0,
      z1.trans (div_le_div_of_nonneg_right b1' hs.le)⟩
  have hq : |h| ≤ 1 / 2 ^ q := by
    refine hhb.trans ?_
    rw [div_le_div_iff₀ hs (by positivity), one_mul]; exact_mod_cast hb
  have hh1 : |h| ≤ 1 := hq.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  obtain ⟨fz, vz⟩ := subM_spec m fx fc (by rw [vc]; exact hh1.trans (by norm_num))
  rw [vc, ← hh] at vz
  have ez := roundAtM_err m h
  rw [← vz] at ez
  have hz1 : |val (sub64M m x (rwF T r 0))| ≤ 1 := by
    rw [vz, abs_le]
    exact roundAtM_between m (by simpa using onGrid_int (-1) (by norm_num)) onGrid_one (abs_le.1 hh1).1 (abs_le.1 hh1).2
  have ez' : |val (sub64M m x (rwF T r 0)) - h| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 200 := by
    have hu : u = 1 / 2 ^ 53 := u_val
    rw [hu] at ez
    have : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
    linarith only [ez, hh1, this]
  -- the scheme
  have hK : (0 : ℝ) < 2 ^ 120 := by positivity
  have hl' : (l1 P : ℝ) ≤ 2 ^ 134 := by exact_mod_cast hl
  have hA : absF (fls ((List.range 7).map fun k => wd T j (k + 1))) ≤ 2 ^ 1000 := by
    refine le_of_mul_le_mul_left ?_ hK
    rw [w3]
    refine hl'.trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fe, e⟩ := est_spec m fma hh1 3 (by norm_num) (pw3M_ok m fz hz1 hh1 ez') _ w1 (by simp [fls]) hA
  rw [← hls] at fe e
  change Fin64 (rowVM m fma T r x) at fe
  change |val (rowVM m fma T r x) - _| ≤ _ at e
  rw [hls] at e
  set v := val (rowVM m fma T r x)
  have hdiv : (l1 P : ℝ) ≤ ((l1 P / 2 ^ 46 : ℕ) + 1) * 2 ^ 46 := by
    have := Nat.lt_div_mul_add (a := l1 P) (b := 2 ^ 46) (by norm_num)
    have h' : l1 P ≤ (l1 P / 2 ^ 46 + 1) * 2 ^ 46 := by rw [Nat.add_mul, one_mul]; exact this.le
    exact_mod_cast h'
  have k1 : |2 ^ 120 * v - ev P h| ≤ ((l1 P / 2 ^ 46 : ℕ) : ℝ) + 1 := by
    rw [← w2, ← mul_sub, abs_mul, abs_of_pos hK]
    refine (mul_le_mul_of_nonneg_left e hK.le).trans ?_
    have h3 : (2 : ℝ) ^ 120 * (4 ^ 3 * (1 / 2 ^ 998)) ≤ 1 / 8 := by norm_num
    have h4 : (2 : ℝ) ^ 120 * (((3 : ℕ) : ℝ) * (1 / 2 ^ 48 * absF (fls ((List.range 7).map fun k => wd T j (k + 1))))) =
        3 / 2 ^ 48 * l1 P := by rw [← w3]; push_cast; ring
    rw [mul_add, h4]
    have h5 : (3 : ℝ) / 2 ^ 48 * l1 P ≤ 3 / 4 * (((l1 P / 2 ^ 46 : ℕ) : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      norm_num at hdiv ⊢; linarith only [hdiv]
    have h6 : (0 : ℝ) ≤ ((l1 P / 2 ^ 46 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [h3, h5, h6]
  have k2 := supIv_spec hS z0 z1
  rw [ev_add, ev_smul, ev, ev_smul] at k2
  have hxc : (a : ℝ) / 2 ^ t + h = val x := by rw [hh]; ring
  have k3 := hF.cen
  have k4 := hF.tay h z0 z1
  rw [hxc] at k4
  have k5 : |2 ^ 120 * F (val x) - C.y - 2 ^ 20 * (h * ev C.S h)| ≤ 2 ^ 62 := by
    have m := mul_le_mul_of_nonneg_right hh1 (by positivity : (0 : ℝ) ≤ 4 / 2 ^ 64)
    have q1 := abs_add_le (F (val x) - F ((a : ℝ) / 2 ^ t) - h * (ev C.S h / 2 ^ 100)) (F ((a : ℝ) / 2 ^ t) - C.y / 2 ^ 120)
    have t2 := mul_le_mul_of_nonneg_left q1 hK.le
    rw [← abs_of_pos hK, ← abs_mul, abs_of_pos hK, show (2 : ℝ) ^ 120 * (F (val x) - F ((a : ℝ) / 2 ^ t) -
      h * (ev C.S h / 2 ^ 100) + (F ((a : ℝ) / 2 ^ t) - C.y / 2 ^ 120)) =
      2 ^ 120 * F (val x) - C.y - 2 ^ 20 * (h * ev C.S h) by ring] at t2
    refine t2.trans ((mul_le_mul_of_nonneg_left (add_le_add (k4.trans m) k3) hK.le).trans (by norm_num))
  have hE' : ((2 : ℝ) ^ 62 + E + ((l1 P / 2 ^ 46 : ℕ) : ℝ) + 2) * 2 ^ 27 + E + 2 ^ 62 + ab q (0 :: P.tail) ≤ (P.headD 0 : ℤ) := by
    have := (Int.cast_le (R := ℝ)).2 hE
    rw [Int.cast_natCast] at this
    refine le_trans (le_of_eq ?_) this
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨t1, t2, t3⟩ := total k1 (by
      rw [show ev P h - C.y - 2 ^ 20 * (h * ev C.S h) = ev P h + ((-1 : ℤ) : ℝ) * (C.y + h * (((2 ^ 20 : ℤ) : ℝ) * ev C.S h)) by
        push_cast; ring]
      exact k2) k5 (ev_head P h) (ab_spec hq (0 :: P.tail)) (ev_le_l1 P hh1) hl' (Nat.cast_nonneg E) (Nat.cast_nonneg _) hE'
  refine ⟨fe, ?_, ?_, ?_⟩
  · rw [← mul_sub, abs_mul, abs_of_pos hK, mul_left_comm] at t1
    exact le_of_mul_le_mul_left t1 hK
  · refine le_of_mul_le_mul_left (le_trans (by norm_num) t2) hK
  · refine le_of_mul_le_mul_left (t3.trans (by norm_num)) hK

/-- **A row** in round-to-nearest. -/
theorem cell_spec {T : List (BitVec 64)} (hT : T.length = 512) {base δ j a t q E : ℕ} {C : F64.TayRow.RowC} (hj : j < 64)
    (h : cellOK T base δ j a t q E C = true) {F : ℝ → ℝ} (hF : Tay F ((a : ℝ) / 2 ^ t) C) {r : BitVec 32}
    (hr : r.toNat = 8 * j) {x : Binary64} (fx : Fin64 x) (h0 : wordAbs ((base + j) * 2 ^ 49) ≤ val x + δ)
    (h1 : val x + δ ≤ wordAbs ((base + j + 1) * 2 ^ 49)) (fma : Bool) :
    Fin64 (rowV fma T r x) ∧ |val (rowV fma T r x) - F (val x)| ≤ 1 / 2 ^ 27 * F (val x) ∧
      1 / 2 ^ 31 ≤ F (val x) ∧ F (val x) ≤ 2 ^ 16 := by
  rw [← rowVM_nearest]
  exact cell_specM .nearest hT hj h hF hr fx h0 h1 fma

end Mathri.Special.BesselI.F32
