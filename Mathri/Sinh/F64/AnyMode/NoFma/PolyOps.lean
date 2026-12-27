/-
For the error of `Mathri.Sinh.shaPoly` (`PolySpec`): the split of `a` at 41 bits, the exact operations on it,
and the operations in the mode with their underflow term.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.PolyFn
public import Mathri.F64.Mode
import Mathri.Sinh.F64.AnyMode.SinhPath
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Sign
import Mathri.F64.Split

@[expose] public section

namespace Mathri.Sinh

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.NoFma Finset
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

namespace Poly

private theorem hi41 {a : Binary64} (ha : Fin64 a) (h1 : 1 / 2 ^ 26 ≤ val a) (h2 : val a ≤ 1 / 2) :
    Fin64 (hi a 41) ∧ ∃ M K e : ℤ, val (hi a 41) = M * 2 ^ e ∧ val a - val (hi a 41) = K * 2 ^ (e - 41) ∧
      0 ≤ M ∧ M < 2 ^ 12 ∧ 2 ^ 11 ≤ M ∧ 0 ≤ K ∧ K < 2 ^ 41 ∧ -100 ≤ e ∧ e ≤ -12 := by
  have hw := toNatBits_lt64 a
  have hfw := (fin_iff_word64 a).1 ha
  obtain ⟨s0, s1, -, -⟩ := val_word_sign a ha
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have ha0 : 0 < val a := lt_of_lt_of_le (by positivity) h1
  have hpos : w < 2 ^ 63 := by
    by_contra c
    have := s1 (not_lt.1 c)
    linarith only [this, ha0]
  have hS : w / 2 ^ 63 = 0 := Nat.div_eq_of_lt hpos
  have hE0 : w / 2 ^ 52 % 2048 ≠ 0 := by
    intro h0
    have h := val_of_word_sub a (by rw [← hwdef]; exact h0)
    rw [← hwdef, hS, ite_eq_right (by norm_num : ¬ (0 : ℕ) = 1), one_mul] at h
    have hf : ((w % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 52 := by
      exact_mod_cast (Nat.mod_lt w (by norm_num : 0 < 2 ^ 52)).le
    have h' : val a ≤ 2 ^ 52 * (2 : ℝ) ^ (-1074 : ℤ) :=
      h.le.trans (mul_le_mul_of_nonneg_right hf (two_zpow_pos _).le)
    have : (2 : ℝ) ^ 52 * (2 : ℝ) ^ (-1074 : ℤ) < 1 / 2 ^ 26 := by norm_num
    exact absurd (h1.trans h') (not_le.2 this)
  have hW := hiWord_eq a 41 (by norm_num)
  rw [← hwdef] at hW
  set w' := hiWord a 41 with hw'def
  have hw' : w' < 2 ^ 64 := by omega
  have hb' : ExecFloat.Binary.toNatBits (hi a 41) = w' := toNatBits_ofNatBits64 w' hw'
  have hE' : w' / 2 ^ 52 % 2048 = w / 2 ^ 52 % 2048 := by rw [hW]; omega
  have hF' : w' % 2 ^ 52 = w % 2 ^ 52 - w % 2 ^ 52 % 2 ^ 41 := by rw [hW]; omega
  have hS' : w' / 2 ^ 63 = 0 := by rw [hW]; omega
  have hfin : Fin64 (hi a 41) := fin_ofNatBits w' hw' (by rw [hE']; exact hfw)
  have hv := val_of_word a ha hE0
  have hv' := val_of_word (hi a 41) hfin (by rw [hb', hE']; exact hE0)
  rw [hb', hE', hF', hS'] at hv'
  rw [← hwdef, hS] at hv
  rw [ite_eq_right (by norm_num : ¬ (0 : ℕ) = 1), one_mul] at hv hv'
  obtain ⟨E, hEd⟩ : ∃ E, w / 2 ^ 52 % 2048 = E := ⟨_, rfl⟩
  obtain ⟨f, hfd⟩ : ∃ f, w % 2 ^ 52 = f := ⟨_, rfl⟩
  rw [hEd, hfd] at hv hv'
  have hf : f < 2 ^ 52 := hfd ▸ Nat.mod_lt _ (by norm_num)
  set g := f % 2 ^ 41 with hgdef
  have hg : g < 2 ^ 41 := Nat.mod_lt _ (by positivity)
  obtain ⟨M, hM, hM1, hM2⟩ : ∃ M : ℕ, 2 ^ 52 + (f - g) = M * 2 ^ 41 ∧ M < 2 ^ 12 ∧ 2 ^ 11 ≤ M :=
    ⟨2 ^ 11 + f / 2 ^ 41, by omega, by omega, by omega⟩
  have hEl : 990 ≤ E := by
    by_contra c
    have c1 : ((2 ^ 52 + f : ℕ) : ℝ) ≤ 2 ^ 53 := by
      exact_mod_cast (show 2 ^ 52 + f ≤ 2 ^ 53 by omega)
    have c2 : (2 : ℝ) ^ ((E : ℤ) - 1075) ≤ 2 ^ (-86 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have c3 := mul_le_mul c1 c2 (two_zpow_pos _).le (by positivity)
    rw [← hv] at c3
    have : (2 : ℝ) ^ 53 * 2 ^ (-86 : ℤ) < 1 / 2 ^ 26 := by norm_num
    exact absurd (h1.trans c3) (not_le.2 this)
  have hEu : E ≤ 1022 := by
    by_contra c
    have c1 : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + f : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ^ 52 ≤ 2 ^ 52 + f by omega)
    have c2 : (2 : ℝ) ^ (-52 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have c3 := mul_le_mul c1 c2 (two_zpow_pos _).le (by positivity)
    rw [← hv] at c3
    have : (1 : ℝ) / 2 < 2 ^ 52 * 2 ^ (-52 : ℤ) := by norm_num
    exact absurd (c3.trans h2) (not_le.2 this)
  have hP : (2 : ℝ) ^ ((E : ℤ) - 1075) = 2 ^ ((E : ℤ) - 1034 - 41) := by
    rw [show (E : ℤ) - 1034 - 41 = (E : ℤ) - 1075 by ring]
  refine ⟨hfin, M, g, (E : ℤ) - 1034, ?_, ?_, by positivity, by exact_mod_cast hM1,
    by exact_mod_cast hM2, by positivity, by exact_mod_cast hg, by omega, by omega⟩
  · rw [hv', hM, show (E : ℤ) - 1075 = (E : ℤ) - 1034 + (-41) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) ((E : ℤ) - 1034) (-41),
      show (2 : ℝ) ^ (-41 : ℤ) = 1 / 2 ^ 41 by norm_num]
    push_cast; ring
  · have : ((2 ^ 52 + (f - g) : ℕ) : ℝ) = ((2 ^ 52 + f : ℕ) : ℝ) - g := by
      rw [Nat.cast_add, Nat.cast_sub (Nat.mod_le _ _), Nat.cast_add]; ring
    rw [hv, hv', this, ← hP, Int.cast_natCast]; ring

theorem w_dec {w : Nat} {q : ℚ} {r : ℝ} (h : decodes w q = true) (e : (q : ℝ) = r) :
    Fin64 (d64 w) ∧ val (d64 w) = r := by
  obtain ⟨f, v⟩ := of_decodes (w := w) (q := q) h
  exact ⟨f, v.trans e⟩

theorem big1 : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem err {r x : ℝ} (h : |r - x| ≤ 2 * u * |x| + 2 * η) :
    |r - x| ≤ 1001 / 1000 / 2 ^ 52 * |x| + 1 / 2 ^ 400 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 400 := by unfold η; norm_num
  have := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) / 2 ^ 52 ≤ 1001 / 1000 / 2 ^ 52 by norm_num) (abs_nonneg x)
  rw [hu] at h
  linarith only [h, hη, this]

theorem mul_op (m : Mode) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (h : |val x * val y| ≤ 8) :
    Fin64 (ExecFloat.Binary.mul x y m) ∧ |val (ExecFloat.Binary.mul x y m) - val x * val y| ≤
      1001 / 1000 / 2 ^ 52 * |val x * val y| + 1 / 2 ^ 400 := by
  obtain ⟨f, e⟩ := mulM_err m fx fy (h.trans big1)
  exact ⟨f, err e⟩

theorem add_op (m : Mode) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (h : |val x + val y| ≤ 8) :
    Fin64 (ExecFloat.Binary.add x y m) ∧ |val (ExecFloat.Binary.add x y m) - (val x + val y)| ≤
      1001 / 1000 / 2 ^ 52 * |val x + val y| + 1 / 2 ^ 400 := by
  obtain ⟨f, e⟩ := addM_err m fx fy (h.trans big1)
  exact ⟨f, err e⟩

/-- A rounded value between two bounds of the exact one. -/
theorem between {r x lo hi : ℝ} (h : |r - x| ≤ 1001 / 1000 / 2 ^ 52 * |x| + 1 / 2 ^ 400)
    (h0 : 0 ≤ x) (hlo : lo ≤ x * (1 - 1 / 2 ^ 51) - 1 / 2 ^ 400)
    (hhi : x * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 400 ≤ hi) : lo ≤ r ∧ r ≤ hi := by
  rw [abs_of_nonneg h0] at h
  have a := abs_le.1 h
  have : (1001 / 1000 / 2 ^ 52 : ℝ) * x ≤ 1 / 2 ^ 51 * x :=
    mul_le_mul_of_nonneg_right (by norm_num) h0
  constructor <;> linarith only [a.1, a.2, this, hlo, hhi]

theorem c6h : Fin64 (d64 wNfC6h) ∧ val (d64 wNfC6h) = 87381 / 2 ^ 19 :=
  w_dec (q := 87381 / 2 ^ 19) (by decide +kernel) (by norm_num)
theorem c6l : Fin64 (d64 wNfC6l) ∧ val (d64 wNfC6l) = 6004799503160661 / 2 ^ 73 :=
  w_dec (q := 6004799503160661 / 2 ^ 73) (by decide +kernel) (by norm_num)
theorem c6 : Fin64 (d64 wNfC6) ∧ val (d64 wNfC6) = 6004799503160661 / 2 ^ 55 :=
  w_dec (q := 6004799503160661 / 2 ^ 55) (by decide +kernel) (by norm_num)
theorem c5 : Fin64 (d64 wS5d) ∧ val (d64 wS5d) = 4803839602528529 / 2 ^ 59 :=
  w_dec (q := 4803839602528529 / 2 ^ 59) (by decide +kernel) (by norm_num)
theorem c7 : Fin64 (d64 wS7d) ∧ val (d64 wS7d) = 3660068268593165 / 2 ^ 64 :=
  w_dec (q := 3660068268593165 / 2 ^ 64) (by decide +kernel) (by norm_num)
theorem c9 : Fin64 (d64 wS9d) ∧ val (d64 wS9d) = 1626697008263629 / 2 ^ 69 :=
  w_dec (q := 1626697008263629 / 2 ^ 69) (by decide +kernel) (by norm_num)
theorem c11 : Fin64 (d64 wNfC11) ∧ val (d64 wNfC11) = 1892883791434041 / 2 ^ 76 :=
  w_dec (q := 1892883791434041 / 2 ^ 76) (by decide +kernel) (by norm_num)
theorem c13 : Fin64 (d64 wNfC13) ∧ val (d64 wNfC13) = 6212541674450185 / 2 ^ 85 :=
  w_dec (q := 6212541674450185 / 2 ^ 85) (by decide +kernel) (by norm_num)
theorem c15 : Fin64 (d64 wNfC15) ∧ val (d64 wNfC15) = 7573384136472607 / 2 ^ 93 :=
  w_dec (q := 7573384136472607 / 2 ^ 93) (by decide +kernel) (by norm_num)

/-- What the split gives: `a = ah + al`, with `ah³·C6h` exact. -/
structure Split (m : Mode) (a : Binary64) : Prop where
  fsh : Fin64 (ExecFloat.Binary.mul (hi a 41) (hi a 41) m)
  vsh : val (ExecFloat.Binary.mul (hi a 41) (hi a 41) m) = val (hi a 41) * val (hi a 41)
  fy : Fin64 (ExecFloat.Binary.mul (ExecFloat.Binary.mul (hi a 41) (hi a 41) m) (hi a 41) m)
  vy : val (ExecFloat.Binary.mul (ExecFloat.Binary.mul (hi a 41) (hi a 41) m) (hi a 41) m) =
    val (hi a 41) * val (hi a 41) * val (hi a 41)
  fp : Fin64 (shaPolyP m a)
  vp : val (shaPolyP m a) = val (hi a 41) * val (hi a 41) * val (hi a 41) * (87381 / 2 ^ 19)
  fah : Fin64 (hi a 41)
  fal : Fin64 (ExecFloat.Binary.sub a (hi a 41) m)
  val' : val (ExecFloat.Binary.sub a (hi a 41) m) = val a - val (hi a 41)
  al0 : 0 ≤ val a - val (hi a 41)
  al1 : val a - val (hi a 41) ≤ val a / 2 ^ 11
  ah0 : 0 ≤ val (hi a 41)

theorem split_spec (m : Mode) {a : Binary64} (ha : Fin64 a) (h1 : 1 / 2 ^ 26 ≤ val a)
    (h2 : val a ≤ 1 / 2) : Split m a := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by positivity) h1
  obtain ⟨fah, M, K, e, vah, val', M0, M1, M2, K0, K1, el, eu⟩ := hi41 ha h1 h2
  obtain ⟨f6h, v6h⟩ := c6h
  set ah := hi a 41 with hah
  set t : ℝ := 2 ^ e with ht
  have t0 : 0 < t := two_zpow_pos _
  have Mr0 : (0 : ℝ) ≤ M := by exact_mod_cast M0
  have Mr1 : (2 : ℝ) ^ 11 ≤ M := by exact_mod_cast M2
  have Kr0 : (0 : ℝ) ≤ K := by exact_mod_cast K0
  have Kr1 : (K : ℝ) ≤ 2 ^ 41 := by exact_mod_cast K1.le
  have t41 : (2 : ℝ) ^ (e - 41) = t / 2 ^ 41 := by
    rw [zpow_sub₀ (by norm_num), show (2 : ℝ) ^ (41 : ℤ) = 2 ^ 41 by norm_num]
  have ah0 : 0 ≤ val ah := by rw [vah]; exact mul_nonneg Mr0 t0.le
  set al := val a - val ah with hal
  have al0 : 0 ≤ al := by rw [val']; exact mul_nonneg Kr0 (two_zpow_pos _).le
  have al1 : al ≤ val a / 2 ^ 11 := by
    have k : al ≤ t := by
      rw [val', t41]
      have := mul_le_mul_of_nonneg_right Kr1 (show 0 ≤ t / 2 ^ 41 by positivity)
      linarith only [this]
    have k2 : 2 ^ 11 * t ≤ val ah := by rw [vah]; exact mul_le_mul_of_nonneg_right Mr1 t0.le
    linarith only [k, k2, hal, al0]
  have aha : val ah ≤ val a := by linarith only [al0, hal]
  have ahl : val a / 2 ≤ val ah := by linarith only [al1, hal, ha0]
  have A1 : val a ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ ha0.le h2 2).trans (by norm_num)
  have aA0 : 0 ≤ val a * val a ^ 2 := mul_nonneg ha0.le (sq_nonneg _)
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := big1
  -- the exact operations
  have Mi : M ^ 2 < 2 ^ 24 := by
    have := pow_lt_pow_left₀ M1 M0 (two_ne_zero)
    exact this.trans_le (by norm_num)
  have Mc : M ^ 3 < 2 ^ 36 := by
    have := pow_lt_pow_left₀ M1 M0 (three_ne_zero)
    exact this.trans_le (by norm_num)
  have vsq : val ah * val ah = ((M ^ 2 : ℤ) : ℝ) * 2 ^ (2 * e) := by
    rw [vah, two_mul, zpow_add₀ (by norm_num), ← ht]; push_cast; ring
  have ah2 : val ah * val ah ≤ 1 / 4 := by
    have := mul_le_mul (aha.trans h2) (aha.trans h2) ah0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [this]
  have ah20 : 0 ≤ val ah * val ah := mul_self_nonneg _
  obtain ⟨fsh, vsh⟩ := mulM_exact m fah fah
    (by rw [abs_of_nonneg ah20]; linarith only [ah2, big])
    (by
      rw [vsq]
      exact onGrid_of_int _ _ (by rw [abs_of_nonneg (pow_nonneg M0 2)]; omega) (by omega))
  set sh := ExecFloat.Binary.mul ah ah m with hsh
  have vcu : val sh * val ah = ((M ^ 3 : ℤ) : ℝ) * 2 ^ (3 * e) := by
    rw [vsh, vah, show 3 * e = e + e + e by ring, zpow_add₀ (by norm_num),
      zpow_add₀ (by norm_num), ← ht]
    push_cast; ring
  set Y := val ah * val ah * val ah with hY
  have Y0 : 0 ≤ Y := mul_nonneg ah20 ah0
  have Ya : Y ≤ val a * val a ^ 2 := by
    have := mul_le_mul (mul_le_mul aha aha ah0 ha0.le) aha ah0 (mul_nonneg ha0.le ha0.le)
    exact this.trans (le_of_eq (by ring))
  have Y1 : Y ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left A1 ha0.le
    linarith only [Ya, this, h2]
  obtain ⟨fy, vy⟩ := mulM_exact m fsh fah
    (by rw [vsh, ← hY, abs_of_nonneg Y0]; linarith only [Y1, big])
    (by
      rw [vcu]
      exact onGrid_of_int _ _ (by rw [abs_of_nonneg (pow_nonneg M0 3)]; omega) (by omega))
  set y := ExecFloat.Binary.mul sh ah m with hy
  rw [vsh, ← hY] at vy
  have vp' : val y * val (d64 wNfC6h) = ((M ^ 3 * 87381 : ℤ) : ℝ) * 2 ^ (3 * e - 19) := by
    rw [show val y = val sh * val ah by rw [vy, vsh], vcu, v6h, zpow_sub₀ (by norm_num),
      show (2 : ℝ) ^ (19 : ℤ) = 2 ^ 19 by norm_num]
    push_cast; ring
  have pbound : Y * (87381 / 2 ^ 19) ≤ val a * val a ^ 2 / 5 := by
    have := mul_le_mul Ya (show (87381 / 2 ^ 19 : ℝ) ≤ 1 / 5 by norm_num) (by positivity) aA0
    linarith only [this]
  have p0 : 0 ≤ Y * (87381 / 2 ^ 19) := mul_nonneg Y0 (by positivity)
  obtain ⟨fp, vp⟩ := mulM_exact m fy f6h
    (by
      rw [vy, v6h, abs_of_nonneg p0]
      have := mul_le_mul_of_nonneg_left A1 ha0.le
      linarith only [pbound, this, h2, big])
    (by
      rw [vp']
      exact onGrid_of_int _ _ (by
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg M0 3) (by norm_num))]; omega) (by omega))
  set p := ExecFloat.Binary.mul y (d64 wNfC6h) m with hp
  rw [vy, v6h] at vp
  have alg : OnGrid (val a - val ah) := by
    rw [← hal, val']
    exact onGrid_of_int _ _ (by rw [abs_of_nonneg K0]; omega) (by omega)
  obtain ⟨fal, vl⟩ := subM_exact m ha fah
    (by rw [← hal, abs_of_nonneg al0]; linarith only [al1, h2, big]) alg
  rw [← hal] at vl
  set dl := ExecFloat.Binary.sub a ah m with hdl
  have eP : shaPolyP m a = p := rfl
  exact ⟨fsh, vsh, fy, vy, eP ▸ fp, eP ▸ vp, fah, fal, vl, al0, al1, ah0⟩

end Poly

end Mathri.Sinh
