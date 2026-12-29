/-
The sine and the cosine of the amplitude of `ellint_1f` in binary64 (`SC`): from one reduction and two rows of
`mathri_sinf_cr`'s table for `2^-12 ≤ |x| < 2^20` (`rowS`, `rowC`), or from a binary64 `sin` and `cos`
(`sc_of_p9`); and what `Mathri.Special.Ellint1.F32.Core` asks (`corIn_of`, `corIn_K`).
-/
module

public import Mathri.Special.Ellint1.F32.Core
public import Mathri.Special.Sincos.F32.Fn
public import Mathri.Special.F64.CallD
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Real.PiBounds
import Mathri.Tan.F32.Lower
import Mathri.Sin.F32.CR.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.Ellint1.F32

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Sin Mathri.Sin.Row Mathri.Special.Sincos FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `sin X`, `cos X` within `2^-42` relatively, neither tiny. -/
structure SC (s c : Binary64) (X : ℝ) : Prop where
  fs : Fin64 s
  fc : Fin64 c
  es : |val s - Real.sin X| ≤ 1 / 2 ^ 42 * |Real.sin X|
  ec : |val c - Real.cos X| ≤ 1 / 2 ^ 42 * |Real.cos X|
  ls : 1 / 2 ^ 61 ≤ |Real.sin X|
  lc : 1 / 2 ^ 61 ≤ |Real.cos X|

def rowS (x : Binary32) : Binary64 := ksin (rwI r20 false x) (r20 (rwC false) x).2
def rowC (x : Binary32) : Binary64 := ksin (rwJ r20 x) (r20 (rwC false) x).2

/-- A row against `V`, the sine or the cosine: `e` is `0` or `32`. -/
private theorem row_err {x : Binary32} (h : rwIn false x) {i : BitVec 32} {e : ℕ}
    (hi : i.toNat = 8 * ((ExecFloat.Binary.toNatBits (r20 (rwC false) x).1 + e) % 128))
    {V : ℝ} (hV : ∀ (K t : ℤ) (j ρ : ℝ), j = K + e - 128 * t → F32.val x = Real.pi * (K / 64 + ρ) →
      Real.sin (Real.pi * (j / 64 + ρ)) = V) (hl : 1 / 2 ^ 32 ≤ |V|) :
    Fin64 (ksin i (r20 (rwC false) x).2) ∧ |val (ksin i (r20 (rwC false) x).2) - V| ≤ 1 / 2 ^ 42 * |V| := by
  obtain ⟨hx, -, hhi⟩ := rwW_in h
  obtain ⟨hC, vC⟩ := rwC_dec false
  obtain ⟨K, hw, hR, hρ, hRρ⟩ := r20_ok hC vC (by norm_num) (by norm_num) hx hhi
  generalize hq : r20 (rwC false) x = q at *
  set X := F32.val x
  set ρ := X / Real.pi - K / 64 with hρd
  set j := (ExecFloat.Binary.toNatBits q.1 + e) % 128 with hj
  have hp := Real.pi_pos
  have hj128 : j < 128 := Nat.mod_lt _ (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K + e - 128 * t :=
    ⟨(K + e) / 128, by simp only [Bool.false_eq_true, ite_false] at hw; rw [hj]; push_cast; omega⟩
  have hV' : Real.sin (Real.pi * (j / 64 + ρ)) = V :=
    hV K t j ρ (by exact_mod_cast ht) (by rw [hρd]; field_simp; ring)
  have hLip := Real.abs_sin_sub_sin_le (Real.pi * (j / 64 + val q.2)) (Real.pi * (j / 64 + ρ))
  rw [hV', ← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos hp] at hLip
  have hρ' : |ρ| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 := hρ.trans (by norm_num)
  have hRb : |val q.2| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 := by
    have a := abs_sub_abs_le_abs_sub (val q.2) ρ
    linarith only [a, hRρ, hρ, hhi]
  obtain ⟨f, e1⟩ := ksin_err hi hj128 hR hRb
  refine ⟨f, ?_⟩
  have a := rho_le hj128 ((phi_le hρ').trans (by norm_num)) hV'
  rw [abs_mul, abs_of_pos hp] at a
  have b := mul_le_mul_of_nonneg_left hRρ hp.le
  have d := mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity : 0 ≤ |X| / 2 ^ 100)
  set S := Real.sin (Real.pi * (j / 64 + val q.2))
  have g := abs_sub_abs_le_abs_sub S V
  have hη := η_le
  have k1 : |S - V| ≤ 1 / 2 ^ 44 * |V| := by linarith only [hLip, a, b, d, hl, hhi]
  refine (abs_sub_le _ S _).trans ?_
  linarith only [e1, k1, g, hη, hl]

/-- **The rows.** -/
theorem row_SC {x : Binary32} (h : rwIn false x) : SC (rowS x) (rowC x) (F32.val x) := by
  obtain ⟨l1, l2⟩ := rw_lower h
  have hw64 := toNatBits_lt64 (r20 (rwC false) x).1
  have hs := row_err h (i := rwI r20 false x) (e := 0) (V := Real.sin (F32.val x)) (by
      rw [rwI, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hw64, show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
      omega) (fun K t j ρ hj hX => by
      rw [show Real.pi * (j / 64 + ρ) = F32.val x - t * (2 * Real.pi) by rw [hj, hX]; push_cast; ring, Real.sin_sub_int_mul_two_pi]) (l1 rfl)
  have hc := row_err h (i := rwJ r20 x) (e := 32) (V := Real.cos (F32.val x)) (by
      rw [rwJ, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hw64, show (127#32).toNat = 2 ^ 7 - 1 from rfl, show (32#32).toNat = 32 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
      omega) (fun K t j ρ hj hX => by
      rw [show Real.pi * (j / 64 + ρ) = F32.val x + Real.pi / 2 - t * (2 * Real.pi) by rw [hj, hX]; push_cast; ring,
        Real.sin_sub_int_mul_two_pi, Real.sin_add_pi_div_two]) l2
  exact ⟨hs.1, hc.1, hs.2, hc.2, le_trans (by norm_num) (l1 rfl), le_trans (by norm_num) l2⟩

/-- From a binary64 sine and cosine within `2^9` ulps. -/
theorem sc_of_p9 {sinD cosD : Binary64 → Binary64} {p q : ℤ} (hs : SinSpec64 sinD p) (hc : Cos.CosSpec64 cosD q) (hp : p ≤ 9) (hq : q ≤ 9)
    {x : Binary32} (hx : F32.Fin32 x) (h : 1 / 2 ^ 26 ≤ |F32.val x|) : SC (sinD (extF x)) (cosD (extF x)) (F32.val x) := by
  obtain ⟨fX, eX⟩ := ext_spec hx
  obtain ⟨l1, l2, -⟩ := Mathri.Tan.f32_sincos_lower61 hx h
  obtain ⟨f1, e1⟩ := hs.1 _ fX
  obtain ⟨f2, e2⟩ := hc.1 _ fX
  have r1 := rel_of_ulp hp e1
  have r2 := rel_of_ulp hq e2
  rw [eX] at r1 r2
  have b : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 43 * (1 / 2 ^ 61) :=
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num : 104 ≤ 1000))).trans (by norm_num)
  exact ⟨f1, f2, by linarith only [r1, l1, b], by linarith only [r2, l2, b], l1, l2⟩

/-! ## What the core asks -/

variable {kd : Binary64}

/-- `k²`, exact, and `1 - k²`. -/
structure MM (mf m1 : Binary64) (m : ℝ) : Prop where
  fm : Fin64 mf
  em : val mf = m
  m0 : 0 ≤ m
  h1 : m ≤ 1
  hm : Ap 1 64 m1 (1 - m)

theorem MM.e1 {mf m1 : Binary64} {m : ℝ} (h : MM mf m1 m) : |val m1 - (1 - m)| ≤ 1 / 2 ^ 52 :=
  h.hm.err.trans (by have := mul_le_mul_of_nonneg_left (show 1 - m ≤ 1 by linarith only [h.m0]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52); linarith only [this])

theorem mm_of {k : Binary32} (hk : F32.Fin32 k) (h : |F32.val k| ≤ 1) :
    MM (extF k * extF k) (d64 0x3ff0000000000000 - extF k * extF k) (F32.val k ^ 2) ∧ (|F32.val k| < 1 → 1 / 2 ^ 24 ≤ 1 - F32.val k ^ 2) := by
  obtain ⟨fk, ek⟩ := ext_spec hk
  obtain ⟨a, e, hv, ha, he⟩ := F32.onGrid_val hk
  obtain ⟨f1, e1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have e1' : val (d64 0x3ff0000000000000) = 1 := by exact_mod_cast e1
  have k0 := abs_nonneg (F32.val k)
  have sq1 : F32.val k ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ k0 h
  have low : |F32.val k| < 1 → 1 / 2 ^ 24 ≤ 1 - F32.val k ^ 2 := fun hlt => by
    have : |F32.val k| ≤ 1 - 1 / 2 ^ 24 := by
      have p : (0 : ℝ) < 2 ^ e := by positivity
      rw [hv, abs_mul, abs_of_pos p, ← Int.cast_abs] at hlt ⊢
      rcases le_or_gt (-24) e with h24 | h24
      · rcases le_or_gt 0 e with h0 | h0
        · have p1 : (1 : ℝ) ≤ 2 ^ e := one_le_zpow₀ (by norm_num) h0
          have : ((|a| : ℤ) : ℝ) < 1 := lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) p1) hlt
          have : |a| < 1 := by exact_mod_cast this
          rw [show |a| = 0 by have := abs_nonneg a; omega]; norm_num
        · obtain ⟨n, rfl⟩ : ∃ n : ℕ, e = -n := ⟨e.toNat + (-e).toNat, by omega⟩
          have n24 : n ≤ 24 := by omega
          rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_one (by positivity)] at hlt
          have h1 : |a| < 2 ^ n := by exact_mod_cast hlt
          have h2 : |a| + 1 ≤ 2 ^ n := h1
          have h3 : ((|a| : ℤ) : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast h2
          have h4 : (1 : ℝ) / 2 ^ 24 ≤ 1 / 2 ^ n := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) n24)
          rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
          have h5 : ((|a| : ℤ) : ℝ) / 2 ^ n + 1 / 2 ^ n ≤ 1 := by rw [← add_div, div_le_one (by positivity)]; exact h3
          linarith only [h4, h5]
      · have p1 : (2 : ℝ) ^ e ≤ 2 ^ (-25 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have p2 : ((|a| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast ha.le
        refine (mul_le_mul p2 p1 p.le (by positivity)).trans (by norm_num)
    have : |F32.val k| ^ 2 ≤ |F32.val k| := by nlinarith only [k0, h]
    rw [← sq_abs]; linarith only [this, ‹|F32.val k| ≤ 1 - 1 / 2 ^ 24›]
  have b : |val (extF k) * val (extF k)| ≤ 2 ^ 64 := by
    rw [ek, ← sq, abs_of_nonneg (sq_nonneg _)]; exact sq1.trans (by norm_num)
  obtain ⟨fm, -⟩ := mul_ok fk fk b
  have vm : val (extF k * extF k) = F32.val k ^ 2 := by
    rw [mul_exact fm ?_, ek, sq]
    rw [ek, hv, show (a : ℝ) * 2 ^ e * (a * 2 ^ e) = ((a * a : ℤ) : ℝ) * 2 ^ (e + e) by
      rw [zpow_add₀ (by norm_num)]; push_cast; ring]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [abs_mul]
    exact lt_of_lt_of_le (mul_lt_mul'' ha ha (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  have m0 := sq_nonneg (F32.val k)
  obtain ⟨fs, es⟩ := sub_ok f1 fm (by rw [e1', vm, abs_of_nonneg (by linarith only [sq1])]; linarith only [m0, show (1 : ℝ) ≤ 2 ^ 64 by norm_num])
  rw [e1', vm] at es
  refine ⟨⟨fm, vm, m0, sq1, fs, by linarith only [sq1], ?_, by linarith only [m0, show (1 : ℝ) ≤ 2 ^ 64 by norm_num], ?_⟩, low⟩
  · rcases h.lt_or_eq with h | h
    · exact .inr (le_trans (by norm_num) (low h))
    · left; rw [← sq_abs, h]; norm_num
  · rw [es]
    rcases h.lt_or_eq with h | h
    · have := rn_err (1 - F32.val k ^ 2)
      rw [abs_of_nonneg (by linarith only [sq1] : 0 ≤ 1 - F32.val k ^ 2)] at this
      have l := low h
      linarith only [this, l]
    · have : F32.val k ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
      rw [this, sub_self, show Model.roundAt fmt (0 : ℝ) = 0 from roundAt_of_onGrid onGrid_zero]; simp

theorem abs_ap {v : Binary64} {V : ℝ} (f : Fin64 v) (h : |val v - V| ≤ 1 / 2 ^ 42 * |V|) (l : 1 / 2 ^ 61 ≤ |V|) (h1 : |V| ≤ 1) :
    (0 < V → Ap 1024 64 v V ∧ 0 < val v) ∧ (V < 0 → Ap 1024 64 (-v) (-V) ∧ val v < 0) := by
  have e : (1024 : ℝ) / 2 ^ 52 = 1 / 2 ^ 42 := by norm_num
  constructor <;> intro s
  · rw [abs_of_pos s] at h l h1
    refine ⟨⟨f, s.le, .inr (le_trans (by norm_num) l), h1.trans (by norm_num), by rw [e]; exact h⟩, ?_⟩
    linarith only [(abs_le.1 h).1, s]
  · rw [abs_of_neg s] at h l h1
    refine ⟨⟨neg_fin f, by linarith only [s], .inr (le_trans (by norm_num) l), h1.trans (by norm_num), ?_⟩, ?_⟩
    · rw [e, val_neg f, show -val v - -V = -(val v - V) by ring, abs_neg]; exact h
    · linarith only [(abs_le.1 h).2, s]

theorem sq_ap {v : Binary64} {V : ℝ} (f : Fin64 v) (h : |val v - V| ≤ 1 / 2 ^ 42 * |V|) (l : 1 / 2 ^ 61 ≤ |V|) (h1 : |V| ≤ 1) :
    Ap 2050 128 (v * v) (V ^ 2) := by
  obtain ⟨p, n⟩ := abs_ap f h l h1
  rcases lt_trichotomy V 0 with s | s | s
  · have a := (n s).1
    have m := a.mul a (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have b : |val v| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (val v) V
      linarith only [this, h, h1]
    obtain ⟨f2, e2⟩ := mul_ok f f (by rw [abs_mul]; exact (mul_le_mul b b (abs_nonneg _) (by norm_num)).trans (by norm_num))
    have e : val (-v * -v) = val (v * v) := by rw [mul_val m.fin, e2, val_neg f, neg_mul_neg]
    have r := m.err
    rw [e, neg_mul_neg, ← sq] at r
    refine ⟨f2, sq_nonneg _, ?_, ?_, r.trans (le_of_eq (by norm_num))⟩
    · have := m.lo; rwa [neg_mul_neg, ← sq] at this
    · have := m.hi; rwa [neg_mul_neg, ← sq] at this
  · rw [s, abs_zero] at l; norm_num at l
  · have a := (p s).1
    have m := a.mul a (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← sq] at m
    exact m.mono (by norm_num) le_rfl

/-- **The arguments of the core** at the amplitude `X`, `c' ≈ |cos X|`. -/
theorem corIn_of {s c mf m1 : Binary64} {X m : ℝ} (h : SC s c X) (hm : MM mf m1 m) (hq : 1 / 2 ^ 48 ≤ 1 - m * Real.sin X ^ 2)
    {c' : Binary64} (hc : Ap 1024 64 c' |Real.cos X|) :
    CorIn m (Real.sin X ^ 2) c' (c * c + m1 * (s * s)) (s * s) mf m1 := by
  have s2 := sq_ap h.fs h.es h.ls (Real.abs_sin_le_one X)
  have c2 := sq_ap h.fc h.ec h.lc (Real.abs_cos_le_one X)
  have a := hm.hm.mul s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := (c2.mono (by norm_num : (2050 : ℝ) ≤ 1 + 2050 + 2) (by norm_num : 128 ≤ 64 + 128)).add a (by norm_num) (by norm_num)
  have cs := Real.sin_sq_add_cos_sq X
  rw [show Real.cos X ^ 2 + (1 - m) * Real.sin X ^ 2 = 1 - m * Real.sin X ^ 2 by linear_combination cs] at b
  have s0 := sq_nonneg (Real.sin X)
  have c0 := sq_nonneg (Real.cos X)
  refine ⟨⟨hm.m0, hm.h1, s0, zero_lt_one, by linarith only [cs, c0], by linarith only [hq, show (0 : ℝ) < 1 / 2 ^ 48 by positivity]⟩, hq, ?_, ?_,
    s2.mono (by norm_num) le_rfl, hm.fm, hm.em, hm.hm.fin, hm.e1⟩
  · rw [show 1 - Real.sin X ^ 2 = |Real.cos X| ^ 2 by rw [sq_abs]; linarith only [cs], Real.sqrt_sq (abs_nonneg _)]; exact hc
  · exact (b.range (l := 64) (le_trans (by norm_num) hq) (by linarith only [mul_nonneg hm.m0 s0, show (1 : ℝ) ≤ 2 ^ 64 by norm_num])).mono (by norm_num) le_rfl

/-- **For the complete integral.** -/
theorem corIn_K {mf m1 : Binary64} {m : ℝ} (hm : MM mf m1 m) (h : 1 / 2 ^ 24 ≤ 1 - m) :
    CorIn m 1 (d64 0) m1 (d64 0x3ff0000000000000) mf m1 := by
  obtain ⟨f0, e0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  refine ⟨⟨hm.m0, hm.h1, zero_le_one, zero_lt_one, le_rfl, by linarith only [h]⟩, by linarith only [h, show (1 : ℝ) / 2 ^ 48 ≤ 1 / 2 ^ 24 by norm_num], ?_, ?_, one_ap (by norm_num) _, hm.fm, hm.em, hm.hm.fin, hm.e1⟩
  · rw [sub_self, Real.sqrt_zero]
    exact (Ap.exact f0 (by simpa using e0) le_rfl (.inl rfl) (by positivity)).mono (by norm_num) le_rfl
  · rw [mul_one]; exact hm.hm.mono (by norm_num) le_rfl

end Mathri.Special.Ellint1.F32
