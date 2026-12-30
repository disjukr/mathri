/-
Operations of the oscillating region's program (`Mathri.Special.BesselN.F64.OscFn`) outside the range of the lemmas on pairs: a sum with a term far below the last place of
the other one, up to the largest doubles (`t2s_far`, `fastD_far`), the renormalization of a pair up to `2^1000` (`Pb.nrmW`), and a quotient below `2^-160`, whatever its
factors (`divd_tiny`).
-/
module

public import Mathri.Special.BesselN.F64.PairDiv
import Mathri.Special.GammaInc.MulTiny
import Mathri.F64.Ovf
import Mathri.F64.EFT
import Mathri.F64.TwoSum
import Mathri.F64.DekkerS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Rounding near a double -/

/-- **A real within a quarter of the spacing of a double rounds to it.** -/
theorem round_self {a z : ℝ} (ha : OnGrid a) (h0 : 1 / 2 ^ 900 ≤ |a|) (h : |z - a| ≤ |a| / 2 ^ 55) : Model.roundAt fmt z = a := by
  have ap : 0 < |a| := lt_of_lt_of_le (by positivity) h0
  obtain ⟨E, E1, E2⟩ : ∃ E : ℤ, (2 : ℝ) ^ E ≤ |a| ∧ |a| < 2 ^ (E + 1) := ⟨Int.log 2 |a|, by exact_mod_cast Int.zpow_log_le_self (b := 2) one_lt_two ap, by
    exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) one_lt_two |a|⟩
  have hE : -901 ≤ E := by
    by_contra c
    have := E2.trans_le (zpow_le_zpow_right₀ one_le_two (show E + 1 ≤ -900 by omega))
    have e : (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 := by norm_num
    rw [e] at this; exact absurd h0 (not_le.2 this)
  -- a grid point above `(1 - 2^-54)·2^E` is a multiple of `2^(E-52)`
  have key : ∀ y, OnGrid y → 2 ^ E * (1 - 1 / 2 ^ 54) ≤ |y| → ∃ k : ℤ, y = k * 2 ^ (E - 52) := by
    rintro y ⟨m, e, rfl, hm, -⟩ hy
    have e0 : (0 : ℝ) < 2 ^ e := by positivity
    have hm' : |(m : ℝ)| ≤ 2 ^ 53 - 1 := by have : |m| ≤ 2 ^ 53 - 1 := by omega
                                            rw [← Int.cast_abs]; exact_mod_cast this
    rw [abs_mul, abs_of_pos e0] at hy
    have g : (2 : ℝ) ^ (E - 53) < 2 ^ e := by
      by_contra c
      have k := hy.trans (mul_le_mul hm' (not_lt.1 c) e0.le (by norm_num))
      have q : (0 : ℝ) < 2 ^ (E - 53) := by positivity
      have s : (2 : ℝ) ^ E = 2 ^ (E - 53) * 2 ^ 53 := by rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
      rw [s] at k
      linarith only [k, q]
    have g := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 g
    refine ⟨m * 2 ^ (e - (E - 52)).toNat, ?_⟩
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2; omega
  have p0 : (0 : ℝ) < 2 ^ E := by positivity
  set y := Model.roundAt fmt z with hy
  have n := round_nearest ha z
  rw [← hy, abs_sub_comm a z] at n
  have d : |y - a| ≤ |a| / 2 ^ 54 := by
    have := abs_add_le (y - z) (z - a)
    rw [sub_add_sub_cancel] at this
    linarith only [this, n, h]
  have ya : 2 ^ E * (1 - 1 / 2 ^ 54) ≤ |y| := by
    have := abs_sub_abs_le_abs_sub a y
    rw [abs_sub_comm] at this
    linarith only [this, d, E1]
  obtain ⟨k, hk⟩ := key y (onGrid_roundAt z) ya
  obtain ⟨l, hl⟩ := key a ha (by linarith only [E1, p0])
  have q0 : (0 : ℝ) < 2 ^ (E - 52) := by positivity
  have s : (2 : ℝ) ^ (E + 1) = 2 ^ (E - 52) * 2 ^ 53 := by rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  rw [s] at E2
  have b : |((k - l : ℤ) : ℝ)| < 1 := by
    have e : y - a = ((k - l : ℤ) : ℝ) * 2 ^ (E - 52) := by rw [hk, hl]; push_cast; ring
    rw [e, abs_mul, abs_of_pos q0] at d
    by_contra c
    have := mul_le_mul_of_nonneg_right (not_lt.1 c) q0.le
    linarith only [this, d, E2, q0]
  have : |k - l| < 1 := by rw [← Int.cast_abs] at b; exact_mod_cast b
  have : k = l := by have := abs_lt.1 this; omega
  rw [hk, hl, this]

/-- Rounding does not cross a double. -/
theorem round_le_self {a z : ℝ} (ha : OnGrid a) (h0 : 1 / 2 ^ 900 ≤ a) (h : z ≤ a * (1 + 1 / 2 ^ 55)) : Model.roundAt fmt z ≤ a := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h0
  have := Model.roundAt_mono fmt h
  rwa [round_self (z := a * (1 + 1 / 2 ^ 55)) ha (by rwa [abs_of_pos a0]) (by
    rw [show a * (1 + 1 / 2 ^ 55) - a = a / 2 ^ 55 by ring, abs_of_pos a0, abs_of_pos (by positivity)])] at this

theorem onGrid_two_pow {k : ℕ} (hk : k ≤ 1000) : OnGrid ((2 : ℝ) ^ k) := by
  have := onGrid_of_int 1 (k : ℤ) (by norm_num) (by omega)
  rwa [Int.cast_one, one_mul, zpow_natCast] at this

variable {x y : Binary64}

/-- A sum whose rounding does not overflow. -/
theorem add_fin_round (fx : Fin64 x) (fy : Fin64 y) (h : |Model.roundAt fmt (val x + val y)| ≤ (Model.posMaxFinite fmt).toReal) : Fin64 (x + y) := by
  obtain ⟨d, hd, hdv⟩ := add_dyadic fx fy
  rw [← hdv] at h
  unfold Fin64 ExecFloat.Binary.isFinite; rw [hd]; exact ((Model.roundDyadic_spec fmt d).1 h).1

/-- `x + y = x` for `y` far below the last place of `x`. -/
theorem add_far (fx : Fin64 x) (fy : Fin64 y) (h0 : 1 / 2 ^ 900 ≤ |val x|) (h : |val y| ≤ |val x| / 2 ^ 55) : Fin64 (x + y) ∧ val (x + y) = val x := by
  have r := round_self (z := val x + val y) (onGrid_val fx) h0 (by rwa [add_sub_cancel_left])
  have f := add_fin_round fx fy (by rw [r]; exact abs_val_le_max fx)
  exact ⟨f, by rw [add_val f, r]⟩

private theorem sub_self_ok {a c : Binary64} (fa : Fin64 a) (fc : Fin64 c) (h : val a = val c) : Fin64 (a - c) ∧ val (a - c) = 0 := by
  have f := sub_fin fa fc (by rw [h, sub_self, abs_zero]; positivity)
  exact ⟨f, by rw [sub_val f, h, sub_self, roundAt_of_onGrid onGrid_zero]⟩

private theorem sub_zero_ok {a c : Binary64} (fa : Fin64 a) (fc : Fin64 c) (h : val c = 0) : Fin64 (a - c) ∧ val (a - c) = val a := by
  have f : Fin64 (a - c) := by
    unfold Fin64 ExecFloat.Binary.isFinite
    rw [ExecFloat.Binary.toModel_hSub]
    refine Model.isFinite_sub_of_abs_toReal_sub_le_posMaxFinite _ _ fmt_ieee fa fc ?_
    have e : |val a - val c| ≤ (Model.posMaxFinite fmt).toReal := by rw [h, sub_zero]; exact abs_val_le_max fa
    exact e
  exact ⟨f, by rw [sub_val f, h, sub_zero, roundAt_of_onGrid (onGrid_val fa)]⟩

theorem fastD_far (fx : Fin64 x) (fy : Fin64 y) (h0 : 1 / 2 ^ 900 ≤ |val x|) (h : |val y| ≤ |val x| / 2 ^ 55) :
    Fin64 (fastD x y).1 ∧ val (fastD x y).1 = val x ∧ Fin64 (fastD x y).2 ∧ val (fastD x y).2 = val y := by
  obtain ⟨f, v⟩ := add_far fx fy h0 h
  obtain ⟨g, w⟩ := sub_self_ok f fx v
  obtain ⟨k, z⟩ := sub_zero_ok fy g w
  exact ⟨f, v, k, z⟩

/-- 2Sum likewise, up to the largest doubles. -/
theorem t2s_far (fx : Fin64 x) (fy : Fin64 y) (h0 : 1 / 2 ^ 900 ≤ |val x|) (h : |val y| ≤ |val x| / 2 ^ 55) :
    Fin64 (t2s x y).1 ∧ val (t2s x y).1 = val x ∧ Fin64 (t2s x y).2 ∧ val (t2s x y).2 = val y := by
  obtain ⟨f, v⟩ := add_far fx fy h0 h
  obtain ⟨g, w⟩ := sub_self_ok f fx v
  obtain ⟨k, z⟩ := sub_zero_ok fy g w
  obtain ⟨a, va⟩ := sub_zero_ok f g w
  obtain ⟨c, vc⟩ := sub_self_ok fx a (by rw [va, v])
  have o := add_fin_round c k (by rw [vc, z, zero_add, roundAt_of_onGrid (onGrid_val fy)]; exact abs_val_le_max fy)
  exact ⟨f, v, o, by show val (x - (x + y - (x + y - x)) + (y - (x + y - x))) = _; rw [add_val o, vc, z, zero_add, roundAt_of_onGrid (onGrid_val fy)]⟩

/-! ## A pair up to `2^1000` -/

variable {p q : Binary64 × Binary64} {X S H L e : ℝ}

/-- The renormalization of a pair whose second word is the smaller one is exact. -/
theorem Pb.nrmW (hp : Pb p X H L e) (hl : |val p.2| ≤ |val p.1|) (hH : |val p.1| ≤ 2 ^ 1010) (hX : |X| + e ≤ S) :
    Pb (nrmD p) X (S + S / 2 ^ 53 + 1 / 2 ^ 1000) (S / 2 ^ 53 + 1 / 2 ^ 1000) e ∧ val (nrmD p).1 = Model.roundAt fmt (val p.1 + val p.2) := by
  have big : (2 : ℝ) ^ 1010 * 8 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have T0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have one : (1 : ℝ) ≤ 2 ^ 1010 := one_le_pow₀ (by norm_num)
  have hS := (hp.sum_le le_rfl).trans hX
  have h2 := abs_add_le (val p.1) (val p.2)
  have fs := add_fin hp.fh hp.fl (h2.trans (by linarith only [hl, hH, big]))
  have es := rerr (val p.1 + val p.2)
  have vs := add_val fs
  rw [← vs] at es
  have t := abs_add_le (val (p.1 + p.2) - (val p.1 + val p.2)) (val p.1 + val p.2)
  rw [sub_add_cancel] at t
  have d := abs_sub (val (p.1 + p.2)) (val p.1)
  have fz := sub_fin fs hp.fh (d.trans (by linarith only [t, es, h2, hl, hH, big, T0, one]))
  have g0 : OnGrid (val (p.1 + p.2) - val p.1) := by
    have := onGrid_neg (ddl_first_exact (onGrid_val hp.fh) (onGrid_val hp.fl) hl)
    rwa [neg_sub, ← vs] at this
  have vz := sub_val fz
  rw [roundAt_of_onGrid g0] at vz
  have e1 : val p.2 - val (p.1 + p.2 - p.1) = -(val (p.1 + p.2) - (val p.1 + val p.2)) := by rw [vz]; ring
  have g1 : OnGrid (val p.2 - val (p.1 + p.2 - p.1)) := by
    rw [e1, vs, neg_sub]
    exact add_err_onGrid (onGrid_val hp.fh) (onGrid_val hp.fl)
  have fw := sub_fin hp.fl fz (by rw [e1, abs_neg]; exact es.trans (by linarith only [h2, hl, hH, big, T0, one]))
  have vw := sub_val fw
  rw [roundAt_of_onGrid g1, e1] at vw
  refine ⟨⟨fs, fw, by show |val (p.1 + p.2)| ≤ _; linarith only [t, es, hS], ?_, ?_⟩, vs⟩
  · show |val (p.2 - (p.1 + p.2 - p.1))| ≤ _
    rw [vw, abs_neg]; linarith only [es, hS]
  · show |val (p.1 + p.2) + val (p.2 - (p.1 + p.2 - p.1)) - _| ≤ _
    rw [vw, show ∀ u v w : ℝ, u + -(u - v) - w = v - w from fun u v w => by ring]; exact hp.e

/-! ## A tiny quotient -/

set_option maxRecDepth 8000 in
/-- The high half of a double, roughly. -/
private theorem dkH_size {a : Binary64} (fa : Fin64 a) (ha : |val a| ≤ 2 ^ 900) : Fin64 (dkH a) ∧ |val (dkH a)| ≤ 4 * |val a| + 1 / 2 ^ 480 := by
  rcases lt_or_ge |val a| ((2 : ℝ) ^ (-484 : ℤ)) with s | s
  · obtain ⟨f, h⟩ := GammaInc.dkH_tiny fa s
    exact ⟨f, h.trans (by linarith only [abs_nonneg (val a)])⟩
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 a
  set m := w % 2 ^ 63 with hm
  have hm0 : 2 ^ 52 ≤ m := by
    by_contra h
    have := abs_val_lt_of_word (x := a) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-484 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, s, h2]
  have hv := val_word fa hm0
  rw [← hwdef, ← hm] at hv
  have habs : |val a| = wordAbs m := by rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
  have b := (wordAbs_bounds m).1
  rw [← habs] at b
  have hm1 : m < 1924 * 2 ^ 52 := by
    by_contra h
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (b.trans (ha.trans_eq (zpow_natCast 2 900).symm))
    push_cast at this
    omega
  set m' := (m + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 with hm'
  set s : ℕ := if w < 2 ^ 63 then 0 else 2 ^ 63 with hs
  have hws : w = s + m := by rw [hs, hm]; split_ifs <;> omega
  have hW : (dkW a).toNat = s + m' := by
    unfold dkW
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (0x4000000#64).toNat = 2 ^ 26 from rfl, ← hwdef, hws, hm', hs]
    split_ifs <;> omega
  have hm2 : m' ≤ m + 2 ^ 26 := by omega
  have hm3 : m ≤ m' + 2 ^ 27 := by omega
  have hm4 : 2 ^ 52 ≤ m' := by omega
  have ht : ExecFloat.Binary.toNatBits (dkH a) = s + m' := by
    unfold dkH; rw [hW]
    exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) _ (by rw [show fmt.bitWidth = 64 by decide, hs]; split_ifs <;> omega)
  have fh : Fin64 (dkH a) := by unfold Fin64; rw [fin_iff_word64, ht, hs]; split_ifs <;> omega
  have hr : (s + m') % 2 ^ 63 = m' := by rw [hs]; split_ifs <;> omega
  refine ⟨fh, ?_⟩
  have vh := val_word fh (by rw [ht, hr]; exact hm4)
  rw [ht, hr] at vh
  have habs' : |val (dkH a)| = wordAbs m' := by rw [vh, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
  rw [habs']
  refine (wordAbs_bounds m').2.le.trans ((zpow_le_zpow_right₀ one_le_two (show ((m' / 2 ^ 52 : ℕ) : ℤ) - 1022 ≤ ((m / 2 ^ 52 : ℕ) : ℤ) - 1023 + 2 by omega)).trans ?_)
  rw [zpow_add₀ two_ne_zero]
  have : (0 : ℝ) < 1 / 2 ^ 480 := by positivity
  norm_num at b ⊢; linarith only [b, this]

private theorem mU {x y : Binary64} {α β U : ℝ} (m : ℝ) (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ α) (hy : |val y| ≤ β) (h : α * β ≤ m * U) (hU : 1 / 2 ^ 980 ≤ U)
    (hU' : U ≤ 2 ^ 600) (hm : m ≤ 1000) : Fin64 (x * y) ∧ |val (x * y)| ≤ (m + 1) * U := by
  have k : |val x * val y| ≤ m * U := by rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans h
  have U0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  have mu := mul_le_mul_of_nonneg_right hm U0.le
  obtain ⟨f, -, e⟩ := op_mul fx fy (k.trans (mu.trans (by linarith only [hU', (by norm_num : (2 : ℝ) ^ 600 * 1000 ≤ 2 ^ 1000)])))
  have t := abs_add_le (val (x * y) - val x * val y) (val x * val y)
  rw [sub_add_cancel] at t
  exact ⟨f, by linarith only [t, e, k, mu, hU, U0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 980 / 2)]⟩

private theorem aU {x y : Binary64} (m n : ℝ) {U : ℝ} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ m * U) (hy : |val y| ≤ n * U) (hU : 1 / 2 ^ 980 ≤ U)
    (hU' : U ≤ 2 ^ 600) (h : m + n ≤ 1000) :
    (Fin64 (x + y) ∧ |val (x + y)| ≤ (m + n + 1) * U) ∧ Fin64 (x - y) ∧ |val (x - y)| ≤ (m + n + 1) * U := by
  have U0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  have mu := mul_le_mul_of_nonneg_right h U0.le
  have b : (m + n) * U ≤ 2 ^ 1000 := mu.trans (by linarith only [hU', (by norm_num : (2 : ℝ) ^ 600 * 1000 ≤ 2 ^ 1000)])
  have k : |val x + val y| ≤ (m + n) * U := (abs_add_le _ _).trans (by linarith only [hx, hy])
  have k' : |val x - val y| ≤ (m + n) * U := (abs_sub _ _).trans (by linarith only [hx, hy])
  obtain ⟨f, -, e⟩ := op_add fx fy (k.trans b)
  obtain ⟨f', -, e'⟩ := op_sub fx fy (k'.trans b)
  have t := abs_add_le (val (x + y) - (val x + val y)) (val x + val y)
  have t' := abs_add_le (val (x - y) - (val x - val y)) (val x - val y)
  rw [sub_add_cancel] at t t'
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 980 / 2 := by norm_num
  exact ⟨⟨f, by linarith only [t, e, k, mu, hU, U0, T]⟩, f', by linarith only [t', e', k', mu, hU, U0, T]⟩

/-- **A quotient that is tiny**, below `2^-160`: no bound of the factors makes its rest a product error, but the rest is tiny. -/
theorem divd_tiny (b : Bool) (f1 : Fin64 p.1) (f2 : Fin64 p.2) (g1 : Fin64 q.1) (g2 : Fin64 q.2) (h2 : val p.2 = 0) (k0 : 1 / 2 ^ 60 ≤ val q.1) (k1 : val q.1 ≤ 2 ^ 520)
    (k2 : |val q.2| ≤ val q.1) (h1 : |val p.1| ≤ 2 ^ 40) (h : |val p.1| ≤ val q.1 / 2 ^ 160) {T : ℝ} (hT : |T| ≤ 1 / 2 ^ 150) :
    Pb (divdD b p q) T (1 / 2 ^ 150) (1 / 2 ^ 150) (3 / 2 ^ 150) := by
  obtain ⟨m, l⟩ := p
  obtain ⟨y, y'⟩ := q
  dsimp only at f1 f2 g1 g2 h2 k0 k1 k2 h1 h
  set K := val y with hK
  have K0 : 0 < K := lt_of_lt_of_le (by positivity) k0
  have aK : |val y| ≤ 1 * K := by rw [← hK, abs_of_pos K0, one_mul]
  obtain ⟨V, hV⟩ : ∃ V, V = |val m| / K + 1 / 2 ^ 400 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = V * K := ⟨_, rfl⟩
  have eU : U = |val m| + 1 / 2 ^ 400 * K := by rw [hU, hV]; field_simp
  have V0 : 1 / 2 ^ 400 ≤ V := by rw [hV]; have : 0 ≤ |val m| / K := by positivity
                                  linarith only [this]
  have V1 : V ≤ 1 / 2 ^ 160 + 1 / 2 ^ 400 := by
    rw [hV]; have : |val m| / K ≤ 1 / 2 ^ 160 := by rw [div_le_iff₀ K0]; linarith only [h]
    linarith only [this]
  have V1' : V ≤ 2 ^ 600 := V1.trans (by norm_num)
  have V0' : 1 / 2 ^ 980 ≤ V := le_trans (by norm_num) V0
  have U0 : 1 / 2 ^ 980 ≤ U := by rw [eU]; linarith only [abs_nonneg (val m), k0, (by norm_num : (1 : ℝ) / 2 ^ 980 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 60))]
  have U1 : U ≤ 2 ^ 600 := by rw [eU]; linarith only [h1, k1, (by norm_num : (2 : ℝ) ^ 40 + 1 / 2 ^ 400 * 2 ^ 520 ≤ 2 ^ 600)]
  have K0' : 1 / 2 ^ 980 ≤ K := le_trans (by norm_num) k0
  have K1 : K ≤ 2 ^ 600 := k1.trans (by norm_num)
  have Up : 0 < U := lt_of_lt_of_le (by positivity) U0
  have Vp : 0 < V := lt_of_lt_of_le (by positivity) V0
  have UK : ∀ {z : ℝ} {c : ℝ}, |z| ≤ c * U → |z / K| ≤ c * V := fun {z c} hz => by
    rw [abs_div, abs_of_pos K0, div_le_iff₀ K0]; rw [hU] at hz; linarith only [hz]
  have mU1 : |val m| ≤ 1 * U := by rw [eU]; have : 0 < 1 / 2 ^ 400 * K := by positivity
                                   linarith only [this]
  -- a quotient by `y`
  have quo : ∀ {z : Binary64} {c : ℝ}, Fin64 z → c ≤ 1000 → |val z| ≤ c * U → Fin64 (z / y) ∧ |val (z / y)| ≤ (c + 1) * V := fun {z c} fz hc hz => by
    have k := UK hz
    have cv := mul_le_mul_of_nonneg_right hc Vp.le
    have f := div_fin fz g1 (by rw [← hK]; exact K0.ne') (by rw [← hK]; exact k.trans (cv.trans ((by linarith only [V1'] : _ ≤ (2 : ℝ) ^ 600 * 1000).trans (by norm_num))))
    have e := rerr (val z / val y)
    rw [← div_val g1 f, ← hK] at e
    have t := abs_add_le (val (z / y) - val z / K) (val z / K)
    rw [sub_add_cancel] at t
    exact ⟨f, by linarith only [t, e, k, cv, V0', Vp, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 980 / 2)]⟩
  obtain ⟨fq, bq⟩ := quo f1 (by norm_num) mU1
  norm_num at bq
  set t := m / y with ht
  obtain ⟨fp, bp⟩ := mU 2 fq g1 bq aK (by rw [hU]; linarith only []) U0 U1 (by norm_num)
  norm_num at bp
  have E : Fin64 (mulE b t y (t * y)) ∧ |val (mulE b t y (t * y))| ≤ 300 * U := by
    cases b
    · obtain ⟨a1, a2⟩ := dkH_size fq (bq.trans (by linarith only [V1, (by norm_num : (2 : ℝ) * (1 / 2 ^ 160 + 1 / 2 ^ 400) ≤ 2 ^ 900)]))
      obtain ⟨c1, c2⟩ := dkH_size g1 (by rw [← hK, abs_of_pos K0]; exact k1.trans (by norm_num))
      replace a2 : |val (dkH t)| ≤ 9 * V := by linarith only [a2, bq, V0, (by norm_num : (1 : ℝ) / 2 ^ 480 ≤ 1 / 2 ^ 400)]
      replace c2 : |val (dkH y)| ≤ 5 * K := by linarith only [c2, aK, k0, (by norm_num : (1 : ℝ) / 2 ^ 480 ≤ 1 / 2 ^ 60)]
      obtain ⟨r1, r2⟩ := mU 45 a1 c1 a2 c2 (by rw [hU]; linarith only []) U0 U1 (by norm_num)
      obtain ⟨-, d1, d2⟩ := aU 1 5 g1 c1 aK c2 K0' K1 (by norm_num)
      obtain ⟨-, e1, e2⟩ := aU 2 9 fq a1 bq a2 V0' V1' (by norm_num)
      norm_num at r2 d2 e2
      obtain ⟨-, u1, u2⟩ := aU 46 3 r1 fp r2 bp U0 U1 (by norm_num)
      obtain ⟨i1, i2⟩ := mU 63 a1 d1 a2 d2 (by rw [hU]; linarith only []) U0 U1 (by norm_num)
      obtain ⟨j1, j2⟩ := mU 60 e1 c1 e2 c2 (by rw [hU]; linarith only []) U0 U1 (by norm_num)
      norm_num at u2 i2 j2
      obtain ⟨⟨v1, v2⟩, -⟩ := aU 64 61 i1 j1 i2 j2 U0 U1 (by norm_num)
      norm_num at v2
      obtain ⟨⟨l1, l2⟩, -⟩ := aU 50 126 u1 v1 u2 v2 U0 U1 (by norm_num)
      obtain ⟨m1, m2⟩ := mU 84 e1 d1 e2 d2 (by rw [hU]; linarith only []) U0 U1 (by norm_num)
      norm_num at l2 m2
      obtain ⟨⟨n1, n2⟩, -⟩ := aU 177 85 l1 m1 l2 m2 U0 U1 (by norm_num)
      exact ⟨n1, n2.trans (by linarith only [Up])⟩
    · have k : |val t * val y| ≤ 2 * U := by rw [abs_mul]; exact (mul_le_mul bq aK (abs_nonneg _) (by positivity)).trans (by rw [hU]; linarith only [])
      have k2 : |val t * val y + val (-(t * y))| ≤ 5 * U := by rw [val_neg fp]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith only [k, bp])
      have f := fma_fin fq g1 (neg_fin fp) (k2.trans ((by linarith only [U1] : _ ≤ (2 : ℝ) ^ 600 * 5).trans (by norm_num)))
      have e := rerr (val t * val y + val (-(t * y)))
      rw [← fma_val f] at e
      have t' := abs_add_le (val (ExecFloat.Binary.fma t y (-(t * y))) - (val t * val y + val (-(t * y)))) (val t * val y + val (-(t * y)))
      rw [sub_add_cancel] at t'
      exact ⟨f, t'.trans (by linarith only [e, k2, U0, Up, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 980)])⟩
  obtain ⟨fE, bE⟩ := E
  obtain ⟨-, a1, a2⟩ := aU 1 3 f1 fp mU1 bp U0 U1 (by norm_num)
  norm_num at a2
  obtain ⟨-, c1, c2⟩ := aU 5 300 a1 fE a2 bE U0 U1 (by norm_num)
  obtain ⟨d1, d2⟩ := mU 2 fq g2 bq k2 (by rw [hU]; linarith only []) U0 U1 (by norm_num)
  norm_num at c2 d2
  obtain ⟨-, e1, e2⟩ := aU 0 3 f2 d1 (by rw [h2]; simp) d2 U0 U1 (by norm_num)
  norm_num at e2
  obtain ⟨⟨r1, r2⟩, -⟩ := aU 306 4 c1 e1 c2 e2 U0 U1 (by norm_num)
  norm_num at r2
  obtain ⟨s1, s2⟩ := quo r1 (by norm_num) r2
  norm_num at s2
  have z1 : |val t| ≤ 1 / 2 ^ 150 := bq.trans (by linarith only [V1, (by norm_num : (2 : ℝ) * (1 / 2 ^ 160 + 1 / 2 ^ 400) ≤ 1 / 2 ^ 150)])
  have z2 := s2.trans (by linarith only [V1, (by norm_num : (312 : ℝ) * (1 / 2 ^ 160 + 1 / 2 ^ 400) ≤ 1 / 2 ^ 150)] : _ ≤ (1 : ℝ) / 2 ^ 150)
  refine ⟨fq, s1, z1, z2, ?_⟩
  have := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add z1 z2)) hT)
  exact this.trans (by linarith only [])

end Mathri.Special.BesselN.F64
