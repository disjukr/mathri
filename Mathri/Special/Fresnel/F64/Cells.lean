/-
The rows of the binary64 `fresnel_s` and `fresnel_c` (docs/fresnel.md) for `1/2 ≤ a ≤ 5.875`: the row of `a` is the
multiple of `1/8` nearest to `v = 2a` (`a < 1`) or `a² + 1`, from the low bits of `v + 1.5·2^49` (`row_of`), and the
functions by it (`cell_spec`), given the checks of the rows (`RowsOK`).
-/
module

public import Mathri.Special.Fresnel.F64.Tay
public import Mathri.Erf.F64.Row.Fn
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.EndsZ
import Mathri.F64.Sign
import Mathri.F64.FastSum
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Erf Mathri.Special.F64 Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words of `1` and `1.5·2^49`. -/
def wO : BitVec 64 := 0x3ff0000000000000#64
def wK : ℕ := 0x4308000000000000

/-- `v`. -/
def vF (b : Bool) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < wO.toNat then a + a
  else if b then ExecFloat.Binary.fma a a (d64 wO.toNat) else a * a + d64 wO.toNat

/-- The start of the row of `v`. -/
def rowR (v : Binary64) : BitVec 32 := ((bits64 (v + d64 wK)).setWidth 32 - 8#32) * 13#32

/-- The words of the kernel in the row `i`. -/
def rowWs (T : List (BitVec 64)) (i : ℕ) : List ℕ := rowW T (BitVec.ofNat 32 i * 13#32) (BitVec.ofNat 32 i * 13#32)

/-- The center in the row `i`. -/
def rowC (T : List (BitVec 64)) (i : ℕ) : ℕ := rwAt T (BitVec.ofNat 32 i * 13#32) 12

/-- The ends of the row, `2^-40` inside of what its checks cover. -/
def cLo (D : TayC) (C : TayRow.RowC) : ℚ := D.c + ((C.u : ℚ) - C.v) / 2 ^ C.s + 1 / 2 ^ 40
def cHi (D : TayC) (C : TayRow.RowC) : ℚ := D.c + ((C.u : ℚ) + C.v) / 2 ^ C.s - 1 / 2 ^ 40

/-- The ends cover the `a` whose `v` is within `1/16` of `j/8`, `j = i + 8`; `a - c` is exact. -/
def endsOK (i : ℕ) (D : TayC) (C : TayRow.RowC) : Bool :=
  decide (cLo D C ≤ (2 * i + 15) / 32 ∨ 9 ≤ i) &&
    decide (cLo D C ≤ 1 ∨ cLo D C ^ 2 ≤ (2 * i + 15) / 16 - 1 - 1 / 2 ^ 46) &&
    decide (((2 * i + 17) / 32 : ℚ) ≤ cHi D C ∨ 1 ≤ cHi D C) &&
    decide (((2 * i + 17) / 16 - 1 + 1 / 2 ^ 46 : ℚ) ≤ cHi D C ^ 2 ∨ i ≤ 6) &&
    decide (0 ≤ cHi D C ∧ 2 * (C.b / 2 ^ C.s : ℚ) ≤ D.c ∧ D.c ≤ 6)

/-- The check of a row. -/
def rowChk (T : List (BitVec 64)) (i : ℕ) (D : TayC) (C : TayRow.RowC) : Bool :=
  TayRow.cellOK (rowWs T i) (rowC T i) D.c (cLo D C) (cHi D C) C && endsOK i D C

/-- The checks of the rows of the tables of `S` and `C`. -/
def RowsOK (TS TC : List (BitVec 64)) : Prop := ∀ i < 277, ∃ D S C, tayOK D S C = true ∧ rowChk TS i D S = true ∧ rowChk TC i D C = true

/-- The function by its row. -/
def rowF (b : Bool) (T : List (BitVec 64)) (a : Binary64) : Binary64 × Binary64 :=
  rowKerF b (rowW T (rowR (vF b a)) (rowR (vF b a))) (a - SL.word (rwAt T (rowR (vF b a)) 12)) (a - SL.word (rwAt T (rowR (vF b a)) 12))

/-! ## The row -/

private theorem wO_spec : Fin64 (d64 wO.toNat) ∧ val (d64 wO.toNat) = 1 := by
  have := of_decodes (w := wO.toNat) (q := 1) (by decide +kernel); push_cast at this; exact this

private theorem wK_spec : Fin64 (d64 wK) ∧ val (d64 wK) = 844424930131968 := by
  have := of_decodes (w := wK) (q := 844424930131968) (by decide +kernel); push_cast at this; exact this

/-- **The shift** for steps of `1/8`. -/
theorem shift8 {v : Binary64} (fv : Fin64 v) (h1 : 1 ≤ val v) (h2 : val v ≤ 36) :
    ∃ j : ℕ, |val v - j / 8| ≤ 1 / 16 ∧ ExecFloat.Binary.toNatBits (v + d64 wK) % 2 ^ 32 = j % 2 ^ 32 := by
  obtain ⟨fC, vC⟩ := wK_spec
  obtain ⟨fk, vk⟩ := add_ok fv fC (by rw [vC, abs_of_nonneg (by linarith only [h1])]; norm_num; linarith only [h2])
  set k := v + d64 wK
  set k0 : ℤ := round (val v * 8) with hk0
  have r1 : |val v * 8 - k0| ≤ 1 / 2 := abs_sub_round _
  obtain ⟨r2, r3⟩ := abs_le.1 r1
  have b0 : (0 : ℤ) ≤ k0 := by
    have : (-1 : ℝ) < k0 := by linarith only [r3, h1]
    have : (-1 : ℤ) < k0 := by exact_mod_cast this
    omega
  have b1 : k0 ≤ 300 := by
    have : (k0 : ℝ) ≤ 300 := by linarith only [r2, h2]
    exact_mod_cast this
  have gk : OnGrid (((6755399441055744 + k0 : ℤ) : ℝ) * 2 ^ (-3 : ℤ)) := onGrid_of_int _ _ (by rw [abs_lt]; omega) (by omega)
  have hn : |val k - (val v + val (d64 wK))| ≤ 1 / 16 := by
    rw [vk]
    refine (round_nearest gk _).trans ?_
    rw [vC, show ((6755399441055744 + k0 : ℤ) : ℝ) * 2 ^ (-3 : ℤ) - (val v + 844424930131968) = -(val v * 8 - k0) / 8 by
      push_cast; norm_num; ring, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith only [r1]
  rw [vC] at hn
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  obtain ⟨n, hN⟩ := exists_int_of_le (onGrid_val fk) 49 (by
    rw [abs_of_nonneg (by linarith only [n1, h1])]; norm_num; linarith only [n1, h1])
  norm_num at hN
  have c1 : (6755399441055744 : ℤ) ≤ n := by
    have : (6755399441055743 : ℝ) < n := by linarith only [hN, n1, h1]
    have : (6755399441055743 : ℤ) < n := by exact_mod_cast this
    omega
  have c2 : n < 6755399441056745 := by
    have : (n : ℝ) < 6755399441056745 := by linarith only [hN, n2, h2]
    exact_mod_cast this
  have hw := toNatBits_mod_normal k fk n (-3) (by rw [hN]; norm_num) (by omega) (by omega) (by omega)
  refine ⟨(n - 6755399441055744).toNat, ?_, by omega⟩
  have e : (((n - 6755399441055744).toNat : ℕ) : ℝ) = n - 6755399441055744 := by
    have : (((n - 6755399441055744).toNat : ℕ) : ℤ) = n - 6755399441055744 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [e, abs_le]; constructor <;> linarith only [hN, n1, n2]

/-- `v`. -/
theorem vF_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ≤ val a) (h2 : val a ≤ 47 / 8) :
    Fin64 (vF b a) ∧ (val a < 1 ∧ val (vF b a) = 2 * val a ∨ 1 ≤ val a ∧ |val (vF b a) - (val a ^ 2 + 1)| ≤ 1 / 2 ^ 46) := by
  obtain ⟨f1, v1⟩ := wO_spec
  have a0 : |val a| = val a := abs_of_nonneg (by linarith only [h1])
  have hw : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign a fa).2.1 (not_lt.1 h); linarith only [this, h1]
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := Nat.mod_eq_of_lt hw
  have e1 : wordAbs wO.toNat = 1 := sp64_wa_one
  have sq1 : val a ^ 2 ≤ 35 := by nlinarith only [h1, h2]
  have sq0 : 0 ≤ val a ^ 2 := sq_nonneg _
  unfold vF
  rw [sp64_bits]
  split_ifs with h hb
  · have hlt : val a < 1 := by
      have := (word_cmp fa (c := wO.toNat) (by decide)).1 (by rw [hm]; exact h)
      rwa [a0, e1] at this
    obtain ⟨f, v⟩ := add_ok fa fa (by rw [← two_mul, abs_mul, a0]; norm_num; linarith only [hlt])
    refine ⟨f, .inl ⟨hlt, ?_⟩⟩
    rw [v, ← two_mul]
    exact roundAt_of_onGrid (onGrid_two_mul (onGrid_val fa))
  · have hge : 1 ≤ val a := by
      have := word_ge fa (c := wO.toNat) (by decide) (by rw [hm]; exact h)
      rwa [a0, e1] at this
    have hs : |val a * val a + val (d64 wO.toNat)| ≤ 36 := by
      rw [v1, abs_of_nonneg (by nlinarith only [sq0])]; linarith only [sq1]
    have f : Fin64 (ExecFloat.Binary.fma a a (d64 wO.toNat)) := fma_fin fa fa f1 (hs.trans (by norm_num))
    refine ⟨f, .inr ⟨hge, ?_⟩⟩
    have e := rn_err (val a * val a + val (d64 wO.toNat))
    rw [← fma_val f] at e
    rw [v1] at e hs
    rw [sq]; norm_num at e ⊢; linarith only [e, hs]
  · have hge : 1 ≤ val a := by
      have := word_ge fa (c := wO.toNat) (by decide) (by rw [hm]; exact h)
      rwa [a0, e1] at this
    have p0 : 0 ≤ val a * val a := mul_self_nonneg _
    have hs : val a * val a ≤ 35 := by rw [← sq]; exact sq1
    obtain ⟨g, u⟩ := mul_ok fa fa (by rw [abs_of_nonneg p0]; exact hs.trans (by norm_num))
    have e := rn_err (val a * val a)
    rw [← u, abs_of_nonneg p0] at e
    have hp : |val (a * a) + val (d64 wO.toNat)| ≤ 37 := by
      have t := abs_sub_abs_le_abs_sub (val (a * a)) (val a * val a)
      rw [abs_of_nonneg p0] at t
      have t2 := abs_add_le (val (a * a)) (val (d64 wO.toNat))
      rw [v1, abs_one] at t2
      rw [v1]; norm_num at e; linarith only [t, t2, e, hs]
    obtain ⟨f, v⟩ := add_ok g f1 (hp.trans (by norm_num))
    refine ⟨f, .inr ⟨hge, ?_⟩⟩
    have e' := rn_err (val (a * a) + val (d64 wO.toNat))
    rw [← v] at e'
    rw [v1] at e' hp
    have t := abs_sub_le (val (a * a + d64 wO.toNat)) (val (a * a) + 1) (val a ^ 2 + 1)
    rw [show val (a * a) + 1 - (val a ^ 2 + 1) = val (a * a) - val a * val a by ring] at t
    norm_num at e e' ⊢; linarith only [t, e, e', hs, hp]

/-- **The row of `a`.** -/
theorem row_of (b : Bool) {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ≤ val a) (h2 : val a ≤ 47 / 8) : ∃ i < 277,
    rowR (vF b a) = BitVec.ofNat 32 i * 13#32 ∧ |val (vF b a) - ((i : ℝ) + 8) / 8| ≤ 1 / 16 := by
  obtain ⟨fv, H⟩ := vF_spec b fa h1 h2
  have hr : 1 ≤ val (vF b a) ∧ val (vF b a) ≤ 35516 / 1000 := by
    rcases H with ⟨l, e⟩ | ⟨l, e⟩
    · constructor <;> linarith only [e, l, h1]
    · obtain ⟨e1, e2⟩ := abs_le.1 e
      norm_num at e1 e2
      constructor <;> nlinarith only [e1, e2, l, h2]
  obtain ⟨j, hj, hw⟩ := shift8 fv hr.1 (by linarith only [hr.2])
  obtain ⟨j1, j2⟩ := abs_le.1 hj
  have g1 : 8 ≤ j := by
    have : (7 : ℝ) < j := by linarith only [j2, hr.1]
    have : 7 < j := by exact_mod_cast this
    omega
  have g2 : j < 285 := by
    have : (j : ℝ) < 285 := by linarith only [j1, hr.2]
    exact_mod_cast this
  refine ⟨j - 8, by omega, ?_, ?_⟩
  · unfold rowR; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_setWidth, sp64_bits, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hw]
    omega
  · rw [Nat.cast_sub g1]; push_cast; rw [sub_add_cancel]; exact hj

/-- The ends of the row cover `a`. -/
theorem ends_spec {b : Bool} {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ≤ val a) (h2 : val a ≤ 47 / 8) {i : ℕ} {D : TayC}
    {C : TayRow.RowC} (h : endsOK i D C = true) (hv : |val (vF b a) - ((i : ℝ) + 8) / 8| ≤ 1 / 16) :
    (cLo D C : ℝ) ≤ val a ∧ val a ≤ cHi D C := by
  simp only [endsOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5, -⟩ := h
  have k5 : (0 : ℝ) ≤ cHi D C := by exact_mod_cast k5
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  obtain ⟨-, H⟩ := vF_spec b fa h1 h2
  rcases H with ⟨l, e⟩ | ⟨l, e⟩
  · constructor
    · rcases k1 with k | k
      · have := (Rat.cast_le (K := ℝ)).2 k; push_cast at this; linarith only [this, e, v1]
      · have : (9 : ℝ) ≤ i := by exact_mod_cast k
        linarith only [this, e, v1, l]
    · rcases k3 with k | k
      · have := (Rat.cast_le (K := ℝ)).2 k; push_cast at this; linarith only [this, e, v2]
      · have : (1 : ℝ) ≤ cHi D C := by exact_mod_cast k
        linarith only [this, l]
  · obtain ⟨e1, e2⟩ := abs_le.1 e
    constructor
    · rcases k2 with k | k
      · have : (cLo D C : ℝ) ≤ 1 := by exact_mod_cast k
        exact this.trans l
      · have := (Rat.cast_le (K := ℝ)).2 k; push_cast at this
        refine le_of_not_gt fun hc => ?_
        have q := pow_lt_pow_left₀ hc (by linarith only [l]) two_ne_zero
        norm_num at this e1 e2; linarith only [this, e1, e2, v1, v2, q]
    · rcases k4 with k | k
      · have := (Rat.cast_le (K := ℝ)).2 k; push_cast at this
        refine le_of_not_gt fun hc => ?_
        have q := pow_lt_pow_left₀ hc k5 two_ne_zero
        norm_num at this e1 e2; linarith only [this, e1, e2, v1, v2, q]
      · have : (i : ℝ) ≤ 6 := by exact_mod_cast k
        have q := one_le_pow₀ l (n := 2)
        norm_num at e1 e2; linarith only [this, e1, v2, q]

/-- `a - c`, exact. -/
private theorem diff_ok {a c : Binary64} {C : TayRow.RowC} {q : ℚ} (fa : Fin64 a) (fc : Fin64 c) (hc : val c = q)
    (h1 : 1 / 2 ≤ val a) (hq : 2 * (C.b / 2 ^ C.s : ℚ) ≤ q) (hq6 : q ≤ 6) (hz : |val a - q| ≤ (C.b : ℝ) / 2 ^ C.s) :
    Fin64 (a - c) ∧ val (a - c) = val a - q ∧ ∃ k : ℤ, val (a - c) * 2 ^ 112 = k := by
  have h := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at h
  have h6 : (q : ℝ) ≤ 6 := by exact_mod_cast hq6
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have hs : Fin64 (a - c) ∧ val (a - c) = val a - val c := by
    obtain ⟨f, v⟩ := sub_ok fa fc (by rw [hc]; norm_num; linarith only [hz, h, h6])
    refine ⟨f, ?_⟩
    rw [v]
    refine Model.roundAt_sub_eq_of_sterbenz_of_same_sign fmt ((onGrid_iff _).2 (onGrid_val fa)) ((onGrid_iff _).2 (onGrid_val fc)) ?_ ?_ ?_
    · rw [hc]; exact mul_nonneg (by linarith only [h1]) (by linarith only [z1, z2, h, h1])
    · rw [hc, abs_of_nonneg (by linarith only [h1] : 0 ≤ val a), abs_of_nonneg (by linarith only [z1, z2, h, h1] : (0 : ℝ) ≤ q)]
      linarith only [z2, h, h1]
    · rw [hc, abs_of_nonneg (by linarith only [h1] : 0 ≤ val a), abs_of_nonneg (by linarith only [z1, z2, h, h1] : (0 : ℝ) ≤ q)]
      linarith only [z1, h]
  refine ⟨hs.1, by rw [hs.2, hc], ?_⟩
  have m : ∀ {y : Binary64}, Fin64 y → 1 / 4 ≤ val y → IsMul (-112) (val y) := by
    intro y fy hy
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fy) (-2) (by rw [abs_of_nonneg (by linarith only [hy])]; norm_num; linarith only [hy])
    exact IsMul.mono ⟨n, hn⟩ (by norm_num)
  obtain ⟨k, hk⟩ := (m fa (by linarith only [h1])).sub (m fc (by rw [hc]; linarith only [z2, h, h1]))
  refine ⟨k, ?_⟩
  rw [hs.2, hk, mul_assoc]; norm_num

/-- **The function by its row.** -/
theorem cell_spec (b : Bool) {F : ℝ → ℝ} {T : List (BitVec 64)}
    (hT : ∀ i < 277, ∃ D C, TayRow.Tay F D.c C ∧ decide (C.u + C.v ≤ C.b) = true ∧ decide (C.v - C.u ≤ C.b) = true ∧ rowChk T i D C = true)
    {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ≤ val a) (h2 : val a ≤ 47 / 8) :
    Fin64 (rowF b T a).1 ∧ Fin64 (rowF b T a).2 ∧
      |val (rowF b T a).1 + val (rowF b T a).2 - F (val a)| ≤ 1 / 2 ^ 54 * |F (val a)| := by
  obtain ⟨i, hi, er, hv⟩ := row_of b fa h1 h2
  obtain ⟨D, C, ht, b1, b2, h⟩ := hT i hi
  have b1 := of_decide_eq_true b1
  have b2 := of_decide_eq_true b2
  simp only [rowChk, Bool.and_eq_true] at h
  obtain ⟨hc, hs⟩ := h
  obtain ⟨l1, l2⟩ := ends_spec fa h1 h2 hs hv
  have hg : TayRow.rngOK (rowC T i) D.c (cLo D C) (cHi D C) C = true := by
    simp only [TayRow.cellOK, Bool.and_eq_true] at hc; exact hc.1.2
  have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
  have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
  obtain ⟨fc, vc, H⟩ := TayRow.rngOK_spec hg
  have p40 : (0 : ℝ) ≤ 1 / 2 ^ 40 := by positivity
  have l1' : (cLo D C : ℝ) - 1 / 2 ^ 40 ≤ val a := by linarith only [l1, p40]
  have l2' : val a ≤ (cHi D C : ℝ) + 1 / 2 ^ 40 := by linarith only [l2, p40]
  obtain ⟨z1, z2⟩ := H _ l1' l2'
  have hp : (0 : ℝ) < 2 ^ C.s := by positivity
  have hz : |val a - D.c| ≤ (C.b : ℝ) / 2 ^ C.s := by
    rw [abs_le, ← neg_div]
    exact ⟨(div_le_div_of_nonneg_right (by linarith only [b2']) hp.le).trans z1, z2.trans (div_le_div_of_nonneg_right b1' hp.le)⟩
  simp only [endsOK, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨fz, vz, g⟩ := diff_ok fa fc vc h1 hs.2.2.1 hs.2.2.2 hz
  have e : (D.c : ℝ) + val (a - SL.word (rowC T i)) = val a := by rw [vz]; ring
  have R := TayRow.cellOK_spec b ht hc fz g (by rw [e]; exact l1') (by rw [e]; exact l2')
  rw [e] at R
  have e2 : rowF b T a = rowKerF b (rowWs T i) (a - SL.word (rowC T i)) (a - SL.word (rowC T i)) := by
    unfold rowF rowWs rowC; rw [er]
  rw [e2]; exact R

end Mathri.Special.Fresnel.F64
