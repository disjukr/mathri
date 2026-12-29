/-
Binary32 rounding of a root computed in binary64 (`cathetusf`, `hypot3f`), from the lemmas behind
`hypotf` (`Mathri.Hypot.F32`), here without the sum of two squares built in:

- `sqrt_chain`: `RN(√RN N)` is within `(3/2 + 2^-28)·2^-53` of `√N`, relatively;
- `round_tiny_sq`: below `2^-126`, `r` within `h/2^51` of `h = √(4M·2^-300)` rounds to binary32 as `h`;
- `round_fast9`, `round_mid9`: `round_fast` and `round_mid` with `9/4` in place of `7/4`.
-/
module

public import Mathri.Hypot.F32.CR.Round
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.RootRound

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Hypot.F32

/-- Two roundings around a square root, relative to a tiny absolute error: `s` within `u·N + η`
of `N`, `r` within `u·√s + η` of `√s`. -/
theorem sqrt_chain {N s r u η : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2 ^ 50)
    (hN : 0 < N) (hηN : η ≤ u * N / 2 ^ 40) (hηh : η ≤ u * Real.sqrt N / 2 ^ 40) (hs0 : 0 ≤ s)
    (hs : |s - N| ≤ u * N + η) (hr : |r - Real.sqrt s| ≤ u * Real.sqrt s + η) :
    |r - Real.sqrt N| ≤ (3 / 2 + 1 / 2 ^ 28) * u * Real.sqrt N := by
  set h := Real.sqrt N with hh
  set q := Real.sqrt s with hq
  have h0 : 0 < h := Real.sqrt_pos.2 hN
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have hN' : N = h ^ 2 := (Real.sq_sqrt hN.le).symm
  have hs' : s = q ^ 2 := (Real.sq_sqrt hs0).symm
  set v := u * (1 + 1 / 2 ^ 40) with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 / 2 ^ 49 := by rw [hv]; nlinarith only [hu, hu0]
  -- `|q² - h²| ≤ v·h²`
  have h1 : |q ^ 2 - h ^ 2| ≤ v * h ^ 2 := by
    rw [← hs', ← hN']; rw [hv]; nlinarith only [hs, hηN]
  have h1' := abs_le.1 h1
  -- `q ≥ (1 - v)·h`
  have h2 : (1 - v) * h ≤ q := by
    have hsq : ((1 - v) * h) ^ 2 ≤ q ^ 2 := by
      have : (1 - v) ^ 2 ≤ 1 - v := by nlinarith only [hv0, hv1]
      nlinarith only [this, h1'.1, sq_nonneg h]
    exact (pow_le_pow_iff_left₀ (by nlinarith only [hv1, h0]) q0 (by norm_num)).1 hsq
  -- `|q - h|·(2 - v)·h ≤ v·h²`
  have h3 : |q - h| ≤ v * (1 / 2 + v) * h := by
    have hqh : q + h ≥ (2 - v) * h := by linarith only [h2]
    have hprod : |q - h| * (q + h) ≤ v * h ^ 2 := by
      rw [← abs_of_nonneg (show 0 ≤ q + h by linarith only [q0, h0]), ← abs_mul,
        show (q - h) * (q + h) = q ^ 2 - h ^ 2 by ring]
      exact h1
    have hd := abs_nonneg (q - h)
    have : |q - h| * ((2 - v) * h) ≤ v * h ^ 2 :=
      (mul_le_mul_of_nonneg_left hqh hd).trans hprod
    have h2v : 0 < 2 - v := by linarith only [hv1]
    -- divide by `h`, then by `2 - v`
    have e1 : |q - h| * (2 - v) ≤ v * h := by
      have : |q - h| * (2 - v) * h ≤ v * h * h := by nlinarith only [this]
      exact le_of_mul_le_mul_right this h0
    have key : v * h ≤ v * (1 / 2 + v) * h * (2 - v) := by
      have h1v : 1 ≤ (1 / 2 + v) * (2 - v) := by nlinarith only [hv0, hv1]
      calc v * h = v * h * 1 := (mul_one _).symm
        _ ≤ v * h * ((1 / 2 + v) * (2 - v)) :=
            mul_le_mul_of_nonneg_left h1v (mul_nonneg hv0 h0.le)
        _ = v * (1 / 2 + v) * h * (2 - v) := by ring
    exact le_of_mul_le_mul_right (e1.trans key) h2v
  have h3' := abs_le.1 h3
  -- `|r - q| ≤ u·q + η`
  have h4 : |r - h| ≤ |r - q| + |q - h| := by
    calc |r - h| = |(r - q) + (q - h)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hq' : q ≤ h + v * (1 / 2 + v) * h := by linarith only [h3'.2]
  have h5 : u * q ≤ u * h + u * (v * (1 / 2 + v) * h) := by nlinarith only [hq', hu0]
  have hvv : v * (1 / 2 + v) ≤ u * (1 / 2 + 1 / 2 ^ 30) := by
    rw [hv]; nlinarith only [hu0, hu]
  have h6 : v * (1 / 2 + v) * h ≤ u * (1 / 2 + 1 / 2 ^ 30) * h := by
    nlinarith only [hvv, h0]
  have h7 : u * (v * (1 / 2 + v) * h) ≤ u * h / 2 ^ 40 := by
    have h40 : v * (1 / 2 + v) ≤ 1 / 2 ^ 40 := by nlinarith only [hvv, hu, hu0]
    calc u * (v * (1 / 2 + v) * h) = u * h * (v * (1 / 2 + v)) := by ring
      _ ≤ u * h * (1 / 2 ^ 40) := mul_le_mul_of_nonneg_left h40 (mul_nonneg hu0 h0.le)
      _ = u * h / 2 ^ 40 := by ring
  calc |r - h| ≤ |r - q| + |q - h| := h4
    _ ≤ (u * q + η) + v * (1 / 2 + v) * h := add_le_add hr h3
    _ ≤ (3 / 2 + 1 / 2 ^ 28) * u * h := by
        linarith only [h5, h6, h7, hηh, mul_nonneg hu0 h0.le]

/-- A square root of `4M` steps `g²` is at least `g/2^26` away from an odd multiple of `g`. -/
private theorem odd_gap {h g : ℝ} {M k : ℤ} (hg : 0 < g) (h0 : 0 ≤ h) (hh : h ^ 2 = 4 * M * g ^ 2)
    (hk0 : 0 < k) (hk1 : k ≤ 2 ^ 25) (hk : k % 2 = 1) (hh1 : h ≤ 2 ^ 25 * g) :
    g / 2 ^ 26 ≤ |h - k * g| := by
  have hodd : (1 : ℝ) ≤ |((4 * M - k ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    have : 4 * M - k ^ 2 ≠ 0 := by
      intro h'
      have : (k ^ 2) % 2 = 1 := by rw [pow_two, Int.mul_emod, hk]; rfl
      omega
    exact_mod_cast Int.one_le_abs this
  have hk1' : (k : ℝ) ≤ 2 ^ 25 := by exact_mod_cast hk1
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hd : |h - k * g| * (h + k * g) = |((4 * M - k ^ 2 : ℤ) : ℝ)| * g ^ 2 := by
    rw [← abs_of_nonneg (show 0 ≤ h + k * g by positivity), ← abs_mul,
      show (h - k * g) * (h + k * g) = h ^ 2 - (k * g) ^ 2 by ring, hh,
      ← abs_of_pos (pow_pos hg 2), ← abs_mul, abs_of_pos (pow_pos hg 2)]
    push_cast; ring_nf
  have hs : h + k * g ≤ 2 ^ 26 * g := by nlinarith only [hh1, hk1', hg]
  have hpos : 0 < h + k * g := by positivity
  have h1 : g ^ 2 ≤ |h - k * g| * (2 ^ 26 * g) := by
    calc g ^ 2 = 1 * g ^ 2 := (one_mul _).symm
      _ ≤ |((4 * M - k ^ 2 : ℤ) : ℝ)| * g ^ 2 := mul_le_mul_of_nonneg_right hodd (sq_nonneg _)
      _ = |h - k * g| * (h + k * g) := hd.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  rw [div_le_iff₀ (by norm_num)]
  nlinarith only [h1, hg]

/-- The core of `round_tiny`, in steps `g = 2^-150`: `R = n·2g` is within `g` of `h`. -/
private theorem tiny_core {h r R g : ℝ} {M n : ℤ} (hp : 0 < g) (hh0 : 0 ≤ h)
    (hN : h ^ 2 = 4 * M * g ^ 2) (hr : r < 2 ^ 24 * g) (hrh : |r - h| ≤ h / 2 ^ 51)
    (hRr : |R - r| ≤ g) (hn : R = n * (2 * g)) (hR0 : 0 ≤ R) (hR1 : R ≤ 2 ^ 24 * g) :
    0 ≤ n ∧ n ≤ 2 ^ 23 ∧ |h - n * (2 * g)| < g := by
  have hrh' := abs_le.1 hrh
  have hh1 : h < 2 ^ 25 * g := by linarith only [hrh'.1, hr, hp]
  have hh2 : h < 101 / 100 * (2 ^ 24 * g) := by linarith only [hrh'.1, hr, hp]
  have hd : |r - h| < g / 2 ^ 26 := by linarith only [hrh, hh2, hp]
  have hd' := abs_lt.1 hd
  have hRr' := abs_le.1 hRr
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) ≤ n := by
      have : 0 ≤ (n : ℝ) * (2 * g) := hn ▸ hR0
      nlinarith only [this, hp]
    exact_mod_cast this
  have hn1 : n ≤ 2 ^ 23 := by
    have : (n : ℝ) ≤ 2 ^ 23 := by
      have : (n : ℝ) * (2 * g) ≤ 2 ^ 24 * g := hn ▸ hR1
      nlinarith only [this, hp]
    exact_mod_cast this
  refine ⟨hn0, hn1, ?_⟩
  rw [← hn]
  by_contra hc
  rw [abs_lt, not_and_or, not_lt, not_lt] at hc
  rcases hc with hc | hc
  · -- below the midpoint `R - g`
    by_cases hn0' : n = 0
    · rw [hn, hn0'] at hc; push_cast at hc; linarith only [hc, hh0, hp]
    have gap := odd_gap hp hh0 hN (k := 2 * n - 1) (by omega) (by omega) (by omega) hh1.le
    push_cast at gap
    rw [hn] at hc hRr'
    rw [abs_of_nonpos (by linarith only [hc])] at gap
    linarith only [gap, hd'.2, hRr'.2, hp, hc]
  · -- above the midpoint `R + g`
    have gap := odd_gap hp hh0 hN (k := 2 * n + 1) (by omega) (by omega) (by omega) hh1.le
    push_cast at gap
    rw [hn] at hc hRr'
    rw [abs_of_nonneg (by linarith only [hc])] at gap
    linarith only [gap, hd'.1, hRr'.1, hp, hc]

set_option maxRecDepth 8000 in
/-- **Below `2^-126`**, `r` rounds as `h`. -/
theorem round_tiny_sq {h r : ℝ} {M : ℤ} (hh0 : 0 ≤ h) (hN : h ^ 2 = 4 * M * (2 ^ (-150 : ℤ)) ^ 2)
    (hr0 : 0 ≤ r) (hr : r < 2 ^ (-126 : ℤ)) (hrh : |r - h| ≤ h / 2 ^ 51) :
    Model.roundAt F32.fmt h = Model.roundAt F32.fmt r := by
  set R := Model.roundAt F32.fmt r with hR
  have hp := F64.two_zpow_pos (-150)
  have e149 : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
    rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have e126 : (2 : ℝ) ^ (-126 : ℤ) = 2 ^ 24 * 2 ^ (-150 : ℤ) := by
    rw [show (-126 : ℤ) = 24 + (-150) by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have hgR : Model.roundAt F32.fmt (2 ^ (-126 : ℤ)) = 2 ^ (-126 : ℤ) :=
    F32.roundAt_of_onGrid (by simpa using F32.onGrid_of_int_le 1 (-126) (by norm_num) (by norm_num))
  have hR0 : 0 ≤ R := by
    have := Model.roundAt_mono F32.fmt hr0
    rwa [show Model.roundAt F32.fmt 0 = 0 from F32.roundAt_of_onGrid F32.onGrid_zero] at this
  have hR1 : R ≤ 2 ^ (-126 : ℤ) := hgR ▸ Model.roundAt_mono F32.fmt hr.le
  -- a grid point within half a step of `r`, and so `R`
  set K : ℤ := ⌊r / 2 ^ (-149 : ℤ) + 1 / 2⌋ with hK
  have hKg : F32.OnGrid ((K : ℝ) * 2 ^ (-149 : ℤ)) := by
    refine F32.onGrid_of_int_le K (-149) ?_ le_rfl
    have hp' := F64.two_zpow_pos (-149)
    have k0 : 0 ≤ K := Int.floor_nonneg.2 (by positivity)
    have k1 : K ≤ 2 ^ 23 := by
      rw [hK, Int.floor_le_iff]
      rw [e149] at hp' ⊢; rw [e126] at hr
      have : r / (2 * 2 ^ (-150 : ℤ)) < 2 ^ 23 := by
        rw [div_lt_iff₀ hp']; linarith only [hr]
      push_cast; linarith only [this]
    rw [abs_of_nonneg k0]; exact k1.trans (by norm_num)
  have hRr : |R - r| ≤ 2 ^ (-150 : ℤ) := by
    refine (F32.round_nearest hKg r).trans ?_
    have hp' := F64.two_zpow_pos (-149)
    have f1 := Int.floor_le (r / 2 ^ (-149 : ℤ) + 1 / 2)
    have f2 := Int.lt_floor_add_one (r / 2 ^ (-149 : ℤ) + 1 / 2)
    rw [← hK] at f1 f2
    have hq : r / 2 ^ (-149 : ℤ) * 2 ^ (-149 : ℤ) = r := div_mul_cancel₀ _ hp'.ne'
    generalize r / 2 ^ (-149 : ℤ) = q at f1 f2 hq
    rw [abs_le, ← hq, e149]
    have m1 := mul_nonneg (show 0 ≤ q + 1 / 2 - K by linarith only [f1]) hp.le
    have m2 := mul_pos (show 0 < K + 1 / 2 - q by linarith only [f2]) hp
    generalize (2 : ℝ) ^ (-150 : ℤ) = g at m1 m2 ⊢
    constructor <;> linarith only [m1, m2]
  obtain ⟨n, hn⟩ := F32_onGrid_int (F32.onGrid_roundAt r)
  rw [← hR, e149] at hn
  have hrh' : |r - h| ≤ h / 2 ^ 51 := hrh
  rw [e126] at hr hR1
  obtain ⟨hn0, hn1, hc⟩ := tiny_core hp hh0 hN hr hrh' hRr hn hR0 hR1
  rw [hn, ← e149]
  rw [← e149] at hc
  refine round32_eq le_rfl hn0 (by omega) (.inl rfl) ?_ (.inl rfl)
  rw [e149, mul_div_cancel_left₀ _ two_ne_zero, ← e149]; exact hc

/-- Below a binary32 midpoint, in the step of `K·2^c` (`c = e + 29`). -/
private theorem round_K {K e : ℤ} {z : ℝ} (hK : 2 ^ 23 ≤ K) (hK1 : K < 2 ^ 24) (he : -178 ≤ e)
    (hlo : -(2 ^ 27 * 2 ^ e) < z - K * 2 ^ (e + 29)) (hhi : z - K * 2 ^ (e + 29) < 2 ^ 28 * 2 ^ e) :
    Model.roundAt F32.fmt z = K * 2 ^ (e + 29) := by
  have hp := F32.two_zpow_pos e
  have hc : (2 : ℝ) ^ (e + 29) = 2 ^ 29 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; ring
  refine round32_eq (by omega) (by omega) (by omega) (.inr hK) ?_ (.inr (.inr ?_))
  · rw [abs_lt, hc]; rw [hc] at hlo hhi; constructor <;> linarith only [hlo, hhi, hp]
  · rw [hc] at hlo ⊢; linarith only [hlo]

/-- Above a binary32 midpoint, in the step of `(K + 1)·2^c` (`c = e + 29`). -/
private theorem round_K1 {K e : ℤ} {z : ℝ} (hK : 2 ^ 23 ≤ K) (hK1 : K < 2 ^ 24) (he : -178 ≤ e)
    (hlo : -(2 ^ 28 * 2 ^ e) < z - (K + 1) * 2 ^ (e + 29))
    (hhi : z - (K + 1) * 2 ^ (e + 29) < 2 ^ 28 * 2 ^ e) :
    Model.roundAt F32.fmt z = (K + 1 : ℤ) * 2 ^ (e + 29) := by
  have hc : (2 : ℝ) ^ (e + 29) = 2 ^ 29 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; ring
  refine round32_eq (by omega) (by omega) (by omega) (.inr (by omega)) ?_ (.inr (.inl (by omega)))
  · push_cast; rw [abs_lt, hc]; rw [hc] at hlo hhi; constructor <;> linarith only [hlo, hhi]

/-- The step and position of a normal word: `n = K·2^29 + L`. -/
private theorem word_split (w : ℕ) :
    ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) =
      (((2 ^ 52 + w % 2 ^ 52) / 2 ^ 29 : ℕ) : ℝ) * 2 ^ 29 + ((w % 2 ^ 29 : ℕ) : ℝ) := by
  have : 2 ^ 52 + w % 2 ^ 52 = (2 ^ 52 + w % 2 ^ 52) / 2 ^ 29 * 2 ^ 29 + w % 2 ^ 29 := by omega
  have h := congrArg (fun k : ℕ => (k : ℝ)) this
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h ⊢
  exact h

/-- **The fast path.** -/
theorem round_fast9 {r : Binary64} (fr : F64.Fin64 r) (hr : (2 : ℝ) ^ (-126 : ℤ) ≤ F64.val r)
    {h : ℝ} (hh : |h - F64.val r| ≤ 9 / 4 * 2 ^ (-53 : ℤ) * F64.val r)
    (ht : ¬ (2 ^ 28 - 2 ≤ ExecFloat.Binary.toNatBits r % 2 ^ 29 ∧
      ExecFloat.Binary.toNatBits r % 2 ^ 29 ≤ 2 ^ 28 + 2)) :
    Model.roundAt F32.fmt h = Model.roundAt F32.fmt (F64.val r) := by
  obtain ⟨hs, hE, hv⟩ := word_normal fr hr
  set w := ExecFloat.Binary.toNatBits r
  set e : ℤ := ((w / 2 ^ 52 : ℕ) : ℤ) - 1075 with he
  set K : ℤ := (((2 ^ 52 + w % 2 ^ 52) / 2 ^ 29 : ℕ) : ℤ) with hK
  set L : ℤ := ((w % 2 ^ 29 : ℕ) : ℤ) with hL
  have hK0 : 2 ^ 23 ≤ K := by omega
  have hK1 : K < 2 ^ 24 := by omega
  have hL0 : 0 ≤ L := by omega
  have hL1 : L < 2 ^ 29 := by omega
  have he0 : -178 ≤ e := by omega
  have hp := F64.two_zpow_pos e
  have hq : (2 : ℝ) ^ (e + 29) = 2 ^ 29 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; ring
  have hval : F64.val r = K * 2 ^ (e + 29) + L * 2 ^ e := by
    rw [hv, word_split, hq, hK, hL, Int.cast_natCast, Int.cast_natCast]; ring
  -- `|h - r| < 7/4·2^e`
  have hn : F64.val r < 2 ^ 53 * 2 ^ e := by
    rw [hval, hq]
    have : (K : ℝ) * 2 ^ 29 + L < 2 ^ 53 := by
      have : K * 2 ^ 29 + L < 2 ^ 53 := by omega
      exact_mod_cast this
    nlinarith only [this, hp]
  have hδ : |h - F64.val r| < 9 / 4 * 2 ^ e := by
    have e53 : (2 : ℝ) ^ (-53 : ℤ) * 2 ^ 53 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have : 9 / 4 * 2 ^ (-53 : ℤ) * F64.val r < 9 / 4 * 2 ^ e := by
      have h53 := F64.two_zpow_pos (-53)
      have := mul_lt_mul_of_pos_left hn h53
      nlinarith only [this, e53, hp]
    exact lt_of_le_of_lt hh this
  have hL' : L ≤ 2 ^ 28 - 3 ∨ 2 ^ 28 + 3 ≤ L := by omega
  -- every `z` within `7/4·2^e` of `r` rounds the same way
  have key : ∀ z : ℝ, |z - F64.val r| < 9 / 4 * 2 ^ e → Model.roundAt F32.fmt z =
      if L ≤ 2 ^ 28 - 3 then (K : ℝ) * 2 ^ (e + 29) else (K + 1 : ℤ) * 2 ^ (e + 29) := by
    intro z hz
    have hz' := abs_lt.1 hz
    rcases hL' with hl | hl
    · rw [ite_eq_left hl]
      have : (L : ℝ) ≤ 2 ^ 28 - 3 := by exact_mod_cast hl
      refine round_K hK0 hK1 he0 ?_ ?_
      · nlinarith only [hz'.1, hval, hp, (show (0 : ℝ) ≤ L by exact_mod_cast hL0)]
      · rw [hq] at hval ⊢; nlinarith only [hz'.2, hval, hp, this]
    · rw [ite_eq_right (show ¬ L ≤ 2 ^ 28 - 3 by omega)]
      have h1 : (2 : ℝ) ^ 28 + 3 ≤ L := by exact_mod_cast hl
      have h2 : (L : ℝ) ≤ 2 ^ 29 - 1 := by exact_mod_cast (show L ≤ 2 ^ 29 - 1 by omega)
      refine round_K1 hK0 hK1 he0 ?_ ?_
      · rw [hq] at hval ⊢; nlinarith only [hz'.1, hval, hp, h1]
      · rw [hq] at hval ⊢; nlinarith only [hz'.2, hval, hp, h2]
  rw [key h hδ, key (F64.val r) (by rw [sub_self, abs_zero]; positivity)]

set_option maxRecDepth 8000 in
/-- **The slow path**: around the midpoint `m`, the words just above and below it. -/
theorem round_mid9 {r : Binary64} (fr : F64.Fin64 r) (hr : (2 : ℝ) ^ (-126 : ℤ) ≤ F64.val r)
    {h : ℝ} (hh : |h - F64.val r| ≤ 9 / 4 * 2 ^ (-53 : ℤ) * F64.val r)
    (ht : 2 ^ 28 - 2 ≤ ExecFloat.Binary.toNatBits r % 2 ^ 29 ∧
      ExecFloat.Binary.toNatBits r % 2 ^ 29 ≤ 2 ^ 28 + 2) :
    F64.Fin64 (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) ∧
    F64.Fin64 (ExecFloat.Binary.ofNatBits (midWord r + 1) : Binary64) ∧
    F64.Fin64 (ExecFloat.Binary.ofNatBits (midWord r - 1) : Binary64) ∧
    (∃ j f : ℤ, F64.val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) = j * 2 ^ f ∧
      0 < j ∧ j < 2 ^ 25 ∧ -150 ≤ f) ∧
    0 < F64.val (ExecFloat.Binary.ofNatBits (midWord r + 1) : Binary64) ∧
    0 < F64.val (ExecFloat.Binary.ofNatBits (midWord r - 1) : Binary64) ∧
    |F64.val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) - F64.val r| ≤
      2 * 2 ^ (-52 : ℤ) * F64.val r ∧
    (F64.val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) < h →
      Model.roundAt F32.fmt h =
        Model.roundAt F32.fmt (F64.val (ExecFloat.Binary.ofNatBits (midWord r + 1) : Binary64))) ∧
    (h < F64.val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) →
      Model.roundAt F32.fmt h =
        Model.roundAt F32.fmt (F64.val (ExecFloat.Binary.ofNatBits (midWord r - 1) : Binary64))) := by
  obtain ⟨hs, hE, hv⟩ := word_normal fr hr
  have hE' : ExecFloat.Binary.toNatBits r / 2 ^ 52 ≤ 2046 := by
    have := (F64.fin_iff_word64 r).1 fr; omega
  unfold midWord
  set w := ExecFloat.Binary.toNatBits r
  set e : ℤ := ((w / 2 ^ 52 : ℕ) : ℤ) - 1075 with he
  set K : ℤ := (((2 ^ 52 + w % 2 ^ 52) / 2 ^ 29 : ℕ) : ℤ) with hK
  set L : ℤ := ((w % 2 ^ 29 : ℕ) : ℤ) with hL
  have hK0 : 2 ^ 23 ≤ K := by omega
  have hK1 : K < 2 ^ 24 := by omega
  have hL2 : 2 ^ 28 - 2 ≤ L ∧ L ≤ 2 ^ 28 + 2 := by omega
  have he0 : -178 ≤ e := by omega
  have hp := F64.two_zpow_pos e
  have hq : (2 : ℝ) ^ (e + 29) = 2 ^ 29 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; ring
  have hval : F64.val r = (K * 2 ^ 29 + L) * 2 ^ e := by
    rw [hv, word_split, hK, hL, Int.cast_natCast, Int.cast_natCast]
  -- the three words
  have wm := word_val (v := w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28) (by omega) (by omega) (by omega)
  have wp := word_val (v := w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 + 1) (by omega) (by omega) (by omega)
  have wn := word_val (v := w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 - 1) (by omega) (by omega) (by omega)
  have eE : ∀ k : ℕ, k ≤ 2 ^ 28 + 1 → 2 ^ 28 - 1 ≤ k →
      (((w / 2 ^ 29 * 2 ^ 29 + k) / 2 ^ 52 : ℕ) : ℤ) - 1075 = e := fun k h1 h2 => by
    rw [he]; congr 2; omega
  have eF : ∀ k : ℕ, k ≤ 2 ^ 28 + 1 → 2 ^ 28 - 1 ≤ k →
      (((2 ^ 52 + (w / 2 ^ 29 * 2 ^ 29 + k) % 2 ^ 52) : ℕ) : ℝ) = K * 2 ^ 29 + k := fun k h1 h2 => by
    have : 2 ^ 52 + (w / 2 ^ 29 * 2 ^ 29 + k) % 2 ^ 52 =
        (2 ^ 52 + w % 2 ^ 52) / 2 ^ 29 * 2 ^ 29 + k := by omega
    rw [this, hK, Int.cast_natCast]; push_cast; ring
  have vm : F64.val (ExecFloat.Binary.ofNatBits (w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28) : Binary64) =
      (K * 2 ^ 29 + 2 ^ 28) * 2 ^ e := by
    rw [wm.2, eE (2 ^ 28) (by norm_num) (by norm_num), eF (2 ^ 28) (by norm_num) (by norm_num)]
    push_cast; ring
  have vp : F64.val (ExecFloat.Binary.ofNatBits (w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 + 1) : Binary64) =
      (K * 2 ^ 29 + 2 ^ 28 + 1) * 2 ^ e := by
    rw [wp.2, show w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 + 1 = w / 2 ^ 29 * 2 ^ 29 + (2 ^ 28 + 1) by ring,
      eE (2 ^ 28 + 1) (by norm_num) (by norm_num), eF (2 ^ 28 + 1) (by norm_num) (by norm_num)]
    push_cast; ring
  have vn : F64.val (ExecFloat.Binary.ofNatBits (w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 - 1) : Binary64) =
      (K * 2 ^ 29 + 2 ^ 28 - 1) * 2 ^ e := by
    rw [wn.2, show w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 - 1 = w / 2 ^ 29 * 2 ^ 29 + (2 ^ 28 - 1) by omega,
      eE (2 ^ 28 - 1) (by norm_num) (by norm_num), eF (2 ^ 28 - 1) (by norm_num) (by norm_num)]
    push_cast; ring
  -- distances
  have hL2' : (2 : ℝ) ^ 28 - 2 ≤ L ∧ (L : ℝ) ≤ 2 ^ 28 + 2 :=
    ⟨by exact_mod_cast hL2.1, by exact_mod_cast hL2.2⟩
  have hn : F64.val r < 2 ^ 53 * 2 ^ e := by
    rw [hval]
    have : (K : ℝ) * 2 ^ 29 + L < 2 ^ 53 := by
      have : K * 2 ^ 29 + L < 2 ^ 53 := by omega
      exact_mod_cast this
    nlinarith only [this, hp]
  have hn' : 2 ^ 52 * 2 ^ e ≤ F64.val r := by
    rw [hval]
    have : (2 : ℝ) ^ 52 ≤ K * 2 ^ 29 + L := by
      have : 2 ^ 52 ≤ K * 2 ^ 29 + L := by omega
      exact_mod_cast this
    nlinarith only [this, hp]
  have e53 : (2 : ℝ) ^ (-53 : ℤ) * 2 ^ 53 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have e52 : (2 : ℝ) ^ (-52 : ℤ) * 2 ^ 52 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have hδ : |h - F64.val r| < 9 / 4 * 2 ^ e := by
    have h53 := F64.two_zpow_pos (-53)
    have := mul_lt_mul_of_pos_left hn h53
    have : 9 / 4 * 2 ^ (-53 : ℤ) * F64.val r < 9 / 4 * 2 ^ e := by nlinarith only [this, e53, hp]
    exact lt_of_le_of_lt hh this
  have hδ' := abs_lt.1 hδ
  have hK' : (2 : ℝ) ^ 23 ≤ K := by exact_mod_cast hK0
  refine ⟨wm.1, wp.1, wn.1, ⟨2 * K + 1, e + 28, ?_, by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vm, zpow_add₀ (by norm_num)]; push_cast; ring
  · rw [vp]; exact mul_pos (by linarith only [hK']) hp
  · rw [vn]; exact mul_pos (by linarith only [hK']) hp
  · rw [vm, hval, show ((K : ℝ) * 2 ^ 29 + 2 ^ 28) * 2 ^ e - (K * 2 ^ 29 + L) * 2 ^ e =
      (2 ^ 28 - L) * 2 ^ e by ring, abs_mul, abs_of_pos hp]
    have h1 : |(2 : ℝ) ^ 28 - L| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hL2']
    have h52 := F64.two_zpow_pos (-52)
    have : 2 * 2 ^ e ≤ 2 * 2 ^ (-52 : ℤ) * F64.val r := by
      have := mul_le_mul_of_nonneg_left hn' h52.le
      nlinarith only [this, e52, hp]
    rw [← hval]
    calc |(2 : ℝ) ^ 28 - L| * 2 ^ e ≤ 2 * 2 ^ e := mul_le_mul_of_nonneg_right h1 hp.le
      _ ≤ _ := this
  · intro hup
    rw [vm] at hup
    rw [round_K1 hK0 hK1 he0 (z := h) ?_ ?_, round_K1 hK0 hK1 he0 ?_ ?_]
    · rw [vp, hq]; nlinarith only [hp]
    · rw [vp, hq]; nlinarith only [hp]
    · rw [hq]; nlinarith only [hup, hp]
    · rw [hq]; rw [hval] at hδ'; nlinarith only [hδ'.2, hL2'.2, hp]
  · intro hdn
    rw [vm] at hdn
    rw [round_K hK0 hK1 he0 (z := h) ?_ ?_, round_K hK0 hK1 he0 ?_ ?_]
    · rw [vn, hq]; nlinarith only [hp]
    · rw [vn, hq]; nlinarith only [hp]
    · rw [hq]; rw [hval] at hδ'; nlinarith only [hδ'.1, hL2'.1, hp]
    · rw [hq]; nlinarith only [hdn, hp]

end Mathri.Special.RootRound
