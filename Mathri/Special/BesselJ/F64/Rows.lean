/-
The tables of the binary64 Bessel functions: 128 rows of 16 words, the center and the 15 words of
`Mathri.Special.BesselJ.F64.kerV`. A row serves the arguments nearest to `i·π/8` (`bJ`), and below 4 those of `Y` serve an eighth
of a binade (`bY`). `chkJ` and `chkY` check a row against balls of the functions at its center.
-/
module

public import Mathri.Special.BesselJ.F64.Ser
public import Mathri.Special.BesselJ.Center
public import Mathri.Special.BesselJ.F32.Facts
import Mathri.Real.PiBounds
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.IR Mathri.Poly Mathri.Special.Ball Mathri.Special.BesselK Mathri.Special.BesselJ FloatLib.Floats

/-- The words of the row `i`. -/
def rowT16 (T : List (BitVec 64)) (i : ℕ) : List ℕ := ((T.drop (16 * i)).take 16).map BitVec.toNat

/-- The value of the row `i`. -/
def rowV (f : Bool) (T : List (BitVec 64)) (i : ℕ) (a : Binary64) : Binary64 × Binary64 :=
  kerV f (wf (rowT16 T i).tail) (a - SL.word ((rowT16 T i).headD 0))

/-- The row `i` gives `F` between `b.1` and `b.2`. -/
def RowOK (F : ℝ → ℝ) (T : List (BitVec 64)) (i : ℕ) (b : ℚ × ℚ) : Prop :=
  ∀ (f : Bool) {a : Binary64}, Fin64 a → (b.1 : ℝ) ≤ val a → val a ≤ b.2 →
    Fin64 ((rowV f T i a).1 + (rowV f T i a).2) ∧ |val ((rowV f T i a).1 + (rowV f T i a).2) - F (val a)| ≤ ulp (F (val a))

/-- `π` within `2^-48`. -/
def piQ : ℚ := 884279719003555 / 2 ^ 48

theorem piQ_ok : |Real.pi - piQ| ≤ 1 / 2 ^ 48 := by
  have l := Mathri.Real.piLo_lt
  have u := Mathri.Real.lt_piHi
  have l' : (piQ - 1 / 2 ^ 48 : ℚ) ≤ Mathri.Real.piLo := by decide +kernel
  have u' : Mathri.Real.piHi ≤ (piQ + 1 / 2 ^ 48 : ℚ) := by decide +kernel
  have l2 := (Rat.cast_le (K := ℝ)).2 l'
  have u2 := (Rat.cast_le (K := ℝ)).2 u'
  push_cast at l2 u2
  rw [abs_le]; constructor <;> linarith only [l, u, l2, u2]

/-- The arguments of the row `i` of `J`. -/
def bJ (i : ℕ) : ℚ × ℚ := ((2 * i - 1) * piQ / 16 - 1 / 2 ^ 20, (2 * i + 1) * piQ / 16 + 1 / 2 ^ 20)

/-- The arguments of the row `i` of `Y`. -/
def bY (i : ℕ) : ℚ × ℚ :=
  if i < 24 then (2 ^ (i / 8) * (8 + (i % 8 : ℕ)) / 16, 2 ^ (i / 8) * (9 + (i % 8 : ℕ)) / 16)
  else if i = 24 then (4, (bJ 10).2) else bJ (i - 14)

/-- The check of a row of `f₀` or `f₁`. -/
def chkR (K : ℕ) (o : Bool) (F : B × B) (T : List (BitVec 64)) (i : ℕ) (b : ℚ × ℚ) (C : Cell) : Bool :=
  force ((rowT16 T i).map Int.ofNat) fun W => match W.map Int.toNat with
    | [] => false
    | wc :: ws => geoOK wc b.1 b.2 C && cellChk K o F ws C

theorem chkR_ok {K : ℕ} {o : Bool} {F : B × B} {T : List (BitVec 64)} {i : ℕ} {b : ℚ × ℚ} {C : Cell} (h : chkR K o F T i b C = true)
    {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) (i0 : In K F.1 (f₀ (C.a / 2 ^ C.j))) (i1 : In K F.2 (f₁ (C.a / 2 ^ C.j))) : RowOK (fnR o f₀ f₁) T i b := by
  rw [chkR, force_eq, List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id] at h
  intro f a fa h0 h1
  unfold rowV
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i wc ws e
  rw [e, List.tail_cons, List.headD_cons]
  rw [Bool.and_eq_true] at h
  obtain ⟨fz, vz, z1, z2, hn⟩ := geoOK_spec h.1 fa h0 h1
  have g := (cellChk_ok hs h.2 i0 i1).ulp f fz z1 z2 (hn.imp (fun h => ⟨h, rfl⟩) id)
  rwa [vz, add_sub_cancel] at g

/-- The check of a row of `J` by the series: the center `a/2^j` of `C`, `N = C.n` terms. -/
def chkS (K n : ℕ) (T : List (BitVec 64)) (i : ℕ) (b : ℚ × ℚ) (C : Cell) : Bool :=
  force ((rowT16 T i).map Int.ofNat) fun W => match W.map Int.toNat with
    | [] => false
    | wc :: ws => geoOK wc b.1 b.2 C && serOK K n C.n C.a C.j C.C.s C.C.b C.C.w &&
      force (pull C.j C.a (2 ^ C.j : ℕ) (serP K n C.n)) fun q => rowQC false K ws C q 0 (C.n + 3)

theorem chkS_ok {K n : ℕ} {T : List (BitVec 64)} {i : ℕ} {b : ℚ × ℚ} {C : Cell} (h : chkS K n T i b C = true) : RowOK (jR n) T i b := by
  rw [chkS, force_eq, List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id] at h
  intro f a fa h0 h1
  unfold rowV
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i wc ws e
  rw [e, List.tail_cons, List.headD_cons]
  rw [Bool.and_eq_true, Bool.and_eq_true, force_eq] at h
  obtain ⟨fz, vz, z1, z2, hn⟩ := geoOK_spec h.1.1 fa h0 h1
  have g := (rowS_of (serLoc h.1.2) h.2).ulp f fz z1 z2 (hn.imp (fun h => ⟨h, rfl⟩) id)
  rwa [vz, add_sub_cancel] at g

/-- The check of the row 0 of `J_n`, centered at 0. -/
def chk0 (K n : ℕ) (T : List (BitVec 64)) (C : Cell) : Bool :=
  force ((rowT16 T 0).map Int.ofNat) fun W => match W.map Int.toNat with
    | [] => false
    | wc :: ws => decodes wc 0 && decide (C.a = 0 ∧ C.j = 0) && serOK K n C.n C.a C.j C.C.s C.C.b C.C.w && decide (C.C.b ≤ C.C.w) &&
      decide ((bJ 0).2 ≤ ((C.C.b + C.C.w : ℤ) : ℚ) / 2 ^ C.C.s) &&
      force (pull C.j C.a (2 ^ C.j : ℕ) (serP K n C.n)) fun q => rowQC true K ws C q 0 (C.n + 3)

/-- **The row 0**: `C.g` is a bound from below of the arguments but 0, which a row without a zero allows. -/
theorem chk0_ok {K n : ℕ} {T : List (BitVec 64)} {C : Cell} (h : chk0 K n T C = true) (f : Bool) {a : Binary64} (fa : Fin64 a)
    (h0 : 0 ≤ val a) (h1 : val a ≤ (bJ 0).2) (hg : (C.z = false ∧ val a = 0) ∨ 1 / 2 ^ C.g ≤ val a) :
    Fin64 ((rowV f T 0 a).1 + (rowV f T 0 a).2) ∧ |val ((rowV f T 0 a).1 + (rowV f T 0 a).2) - jR n (val a)| ≤ ulp (jR n (val a)) := by
  rw [chk0, force_eq, List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id] at h
  unfold rowV
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i wc ws e
  rw [e, List.tail_cons, List.headD_cons]
  simp only [Bool.and_eq_true, decide_eq_true_eq, force_eq] at h
  obtain ⟨⟨⟨⟨⟨hc, ha, hj⟩, hs⟩, hb⟩, hu⟩, hq⟩ := h
  obtain ⟨fc, vc⟩ := of_decodes hc
  rw [Rat.cast_zero] at vc
  have vc' : val (SL.word wc) = 0 := vc
  have hu' := (Rat.cast_le (K := ℝ)).2 hu
  push_cast at hu'
  obtain ⟨fz, vz⟩ := sub_ex (x := a) (y := SL.word wc) fa fc (by rw [vc', sub_zero]; exact onGrid_val fa) (by
    rw [vc', sub_zero, abs_of_nonneg h0]; exact h1.trans ((Rat.cast_le (K := ℝ)).2 (show (bJ 0).2 ≤ 2 ^ 64 by decide +kernel) |>.trans (by push_cast; norm_num)))
  rw [vc', sub_zero] at vz
  have hb' : (C.C.b : ℝ) ≤ C.C.w := by exact_mod_cast hb
  have hq' : rowQC C.z K ws C (pull C.j C.a (2 ^ C.j : ℕ) (serP K n C.n)) 0 (C.n + 3) = true := by
    cases z0 : C.z with
    | true => exact hq
    | false => simpa only [rowQC, z0, Bool.false_eq_true, ite_false] using hq
  have g := (rowS_of (serLoc hs) hq').ulp f fz (by rw [vz]; exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith only [hb']) (by positivity)) h0)
    (by rw [vz]; exact h1.trans hu') (hg.imp (fun h => ⟨by rw [vz]; exact h.2, h.1⟩) fun h => by rw [vz, abs_of_nonneg h0]; exact h)
  rwa [ha, vz, Nat.cast_zero, zero_div, zero_add] at g

/-- The row `i` of `J_0`, or of `J_1` if `o`. -/
def chkJ (K N : ℕ) (o : Bool) (T : List (BitVec 64)) (i : ℕ) (C : Cell) : Bool :=
  cenOK N C.a C.j && chkR K o (cenJ K N C.j C.a) T i (bJ i) C

theorem chkJ_ok {K N : ℕ} {o : Bool} {T : List (BitVec 64)} {i : ℕ} {C : Cell} (h : chkJ K N o T i C = true) : RowOK (jR o.toNat) T i (bJ i) := by
  rw [chkJ, Bool.and_eq_true] at h
  obtain ⟨i0, i1⟩ := cenJ_ok (P := K) h.1
  have := chkR_ok h.2 sol_j i0 i1
  cases o <;> exact this

/-- The row `i` of `Y_0`, or of `Y_1` if `o`; `T2` is a ball of `2/π`. -/
def chkY (K N Nl : ℕ) (T2 : B) (o : Bool) (T : List (BitVec 64)) (i : ℕ) (C : Cell) : Bool :=
  cenOK N C.a C.j && piOK K T2 && decide (K ≤ 280) &&
    forceN C.a.log2 fun e => decide (2 ^ e ≤ C.a) && decide (C.a ≤ 3 * 2 ^ e) && chkR K o (cenY K N Nl e C.j C.a (F32.gB K) T2) T i (bY i) C

theorem chkY_ok {K N Nl : ℕ} {T2 : B} {o : Bool} {T : List (BitVec 64)} {i : ℕ} {C : Cell} (h : chkY K N Nl T2 o T i C = true) :
    RowOK (yR o.toNat) T i (bY i) := by
  simp only [chkY, forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩ := h
  obtain ⟨i0, i1⟩ := cenY_ok (P := K) (Nl := Nl) (F32.gB_ok h4) (piOK_spec h3) h1 h5 h6
  have := chkR_ok h7 sol_y i0 i1
  cases o <;> exact this

end Mathri.Special.BesselJ.F64
