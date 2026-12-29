/-
The binary32 `riemann_zeta` below `-80` (`far_spec`): `+0` at the even integers, and elsewhere the infinity
of the sign of `ζ`, whose magnitude is above `2^130` there: the distance of `s` from the even integers is
at least `2^-17`.
-/
module

public import Mathri.Special.RiemannZeta.F32.Fn
public import Mathri.Special.RiemannZeta.EulerMac
public import Mathri.Pow.Spec
import Mathri.Special.RiemannZeta.Reflect
import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow

private theorem low25 (w : BitVec 32) : (w &&& 0x1ffffff#32 = 0#32) ↔ w.toNat % 2 ^ 25 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, show (0x1ffffff#32).toNat = 2 ^ 25 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem sgn_bit (w : BitVec 32) :
    (0x7f800000#32 ||| ((w <<< 6) &&& 0x80000000#32)).toNat =
      if w.toNat % 2 ^ 26 < 2 ^ 25 then 0x7f800000 else 0xff800000 := by
  have h : (w <<< 6) &&& 0x80000000#32 = if w.toNat % 2 ^ 26 < 2 ^ 25 then 0#32 else 0x80000000#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    split_ifs with h
    · rw [decide_eq_false (by omega)]; rfl
    · rw [decide_eq_true (by omega)]; rfl
  rw [h]; split_ifs <;> rfl

/-- The residue `q = 2^24·(x mod 4)` that the program reads, for `-2^25 < x ≤ -80`. -/
private theorem far_word {x : Binary32} (hx : F32.Fin32 x) (h1 : F32.val x ≤ -80) (h2 : -(2 : ℝ) ^ 25 < F32.val x) :
    ∃ a : ℤ, ∃ q : ℕ, q < 2 ^ 26 ∧ 128 ∣ q ∧ F32.val x = 4 * a + q / 2 ^ 24 ∧
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x + c64 wSg))).setWidth 32).toNat % 2 ^ 26 = q := by
  obtain ⟨fx, vx⟩ := ext_spec hx
  obtain ⟨fc, vc⟩ : Fin64 (c64 wSg) ∧ val (c64 wSg) = 402653184 := by
    have := of_decodes (w := wSg) (q := 402653184) (by decide +kernel)
    push_cast at this; exact this
  obtain ⟨k, hk⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 6 (by
    rw [abs_of_neg (by linarith only [h1])]; norm_num; linarith only [h1])
  rw [show (2 : ℝ) ^ ((6 : ℤ) - 23) = 128 / 2 ^ 24 by norm_num] at hk
  have e : F32.val x + 402653184 = ((k * 128 + 402653184 * 2 ^ 24 : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by
    rw [hk, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; push_cast; ring
  have kX : (k : ℝ) * 128 = F32.val x * 2 ^ 24 := by rw [hk]; ring
  have k1 : k * 128 < 0 := by
    have : (k : ℝ) * 128 < 0 := by rw [kX]; linarith only [h1]
    exact_mod_cast this
  have k2 : -(2 : ℤ) ^ 49 < k * 128 := by
    have : -(2 : ℝ) ^ 49 < k * 128 := by rw [kX]; linarith only [h2]
    exact_mod_cast this
  have hg : OnGrid (F32.val x + 402653184) := by
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    rw [abs_lt]; constructor <;> omega
  obtain ⟨fs, vs⟩ := addM_spec .nearest fx fc (by
    rw [vx, vc]
    refine le_trans (b := (2 : ℝ) ^ (30 : ℤ)) ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [abs_le]; norm_num
    constructor <;> linarith only [h1, h2])
  rw [vx, vc, roundAtM_of_onGrid _ hg, e] at vs
  change Fin64 (extF x + c64 wSg) at fs
  change val (extF x + c64 wSg) = _ at vs
  have hw := toNatBits_mod_normal _ fs _ (-24) vs (by omega) (by omega) (by norm_num)
  refine ⟨k * 128 / 2 ^ 26, (k * 128 % 2 ^ 26).toNat, by omega, by omega, ?_, ?_⟩
  · have h3 : k * 128 = 2 ^ 26 * (k * 128 / 2 ^ 26) + ((k * 128 % 2 ^ 26).toNat : ℤ) := by omega
    have h4 : (k : ℝ) * 128 = 2 ^ 26 * ((k * 128 / 2 ^ 26 : ℤ) : ℝ) + (((k * 128 % 2 ^ 26).toNat : ℕ) : ℝ) := by
      exact_mod_cast h3
    rw [hk, show (k : ℝ) * (128 / 2 ^ 24) = k * 128 / 2 ^ 24 by ring, h4]; ring
  · have hb := toNatBits_lt64 (extF x + c64 wSg)
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
    clear * - hw
    generalize ExecFloat.Binary.toNatBits (extF x + c64 wSg) = b at *
    omega

private theorem sin_shift (s : ℝ) : Real.sin (Real.pi * s / 2) = -Real.sin (Real.pi * (s - 2) / 2) := by
  rw [show Real.pi * s / 2 = Real.pi * (s - 2) / 2 + Real.pi by ring, Real.sin_add_pi]

/-- `sin(πs/2) ≥ 2^-17` at `s = 4a + t`, `2^-17 ≤ t ≤ 2 - 2^-17`. -/
private theorem sin_mid {s t : ℝ} {a : ℤ} (hs : s = 4 * a + t) (h0 : 1 / 2 ^ 17 ≤ t) (h1 : t ≤ 2 - 1 / 2 ^ 17) :
    1 / 2 ^ 17 ≤ Real.sin (Real.pi * s / 2) := by
  have p : (0 : ℝ) < 1 / 2 ^ 17 := by positivity
  rcases le_total t 1 with h | h
  · exact h0.trans (sin_ge (a := a) (by linarith only [h0, p]) h (.inl hs))
  · exact le_trans (by linarith only [h1]) (sin_ge (s := s) (t := 2 - t) (a := a) (by linarith only [h1, p])
      (by linarith only [h]) (.inr (by rw [hs]; ring)))

/-- **Below `-80`.** -/
theorem far_spec {x : Binary32} (hx : F32.Fin32 x) (h1 : F32.val x ≤ -80) :
    let r := farF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x)
    ((∃ n : ℕ, F32.val x = -(2 * (n + 1))) ∧ r = ExecFloat.Binary.ofNatBits 0) ∨
      ((¬ ∃ n : ℕ, F32.val x = -(2 * (n + 1))) ∧ r = infOf32 (zetaR (F32.val x)) ∧
        2 ^ 130 < |zetaR (F32.val x)|) := by
  intro r
  have hb := F32.bits32_lt x
  have hneg : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
    by_contra h
    have := (F32.val_word_sign x hx).1 (not_le.1 h)
    linarith only [this, h1]
  have hc := F32.word_cmp32 hx (c := 0x4c000000) (by norm_num)
  rw [show F32.wordAbs32 0x4c000000 = 2 ^ 25 by norm_num [F32.wordAbs32], abs_of_neg (by linarith only [h1])] at hc
  have even_of : ∀ m : ℤ, F32.val x = 2 * m → ∃ n : ℕ, F32.val x = -(2 * (n + 1)) := by
    intro m hm
    have : m < 0 := by
      have : (m : ℝ) < 0 := by linarith only [hm, h1]
      exact_mod_cast this
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n + 1) := ⟨(-m - 1).toNat, by omega⟩
    exact ⟨n, by rw [hm]; push_cast; ring⟩
  by_cases hw : ExecFloat.Binary.toNatBits x < 0xcc000000
  · have h2 := hc.1 (by omega)
    obtain ⟨a, q, hq, hd, hX, hq'⟩ := far_word hx h1 (by linarith only [h2])
    have hr : r = farF _ _ := rfl
    clear_value r
    unfold farF at hr
    rw [ite_eq_left (by simp only [BitVec.toNat_ofNat]; omega)] at hr
    dsimp only at hr
    generalize (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x + c64 wSg))).setWidth 32 = w at *
    rw [sgn_bit, hq'] at hr
    by_cases h0 : w.toNat % 2 ^ 25 = 0
    · rw [ite_eq_left ((low25 w).2 h0)] at hr
      left
      refine ⟨?_, hr⟩
      obtain ⟨e, he⟩ : 2 ^ 25 ∣ q := by omega
      refine even_of (2 * a + e) ?_
      rw [hX, he]; push_cast; ring
    · rw [ite_eq_right (fun h => h0 ((low25 w).1 h))] at hr
      right
      obtain ⟨e, he⟩ := hd
      have hqR : (q : ℝ) = 128 * e := by rw [he]; push_cast; ring
      refine ⟨?_, ?_⟩
      · rintro ⟨n, hn⟩
        rw [hX] at hn
        have : (2 : ℝ) ^ 26 * a + q = -(2 ^ 25 * (n + 1)) := by linarith only [hn]
        have : (2 : ℤ) ^ 26 * a + q = -(2 ^ 25 * (n + 1)) := by exact_mod_cast this
        omega
      have hs0 : F32.val x < 0 := by linarith only [h1]
      by_cases hs : q < 2 ^ 25
      · rw [ite_eq_left hs] at hr
        have e1 : (1 : ℝ) ≤ e := by exact_mod_cast (by omega : 1 ≤ e)
        have e2 : (e : ℝ) ≤ 2 ^ 18 - 1 := by
          have : (e : ℝ) + 1 ≤ 2 ^ 18 := by exact_mod_cast (by omega : e + 1 ≤ 2 ^ 18)
          linarith only [this]
        have hS := sin_mid (a := a) hX (by rw [hqR]; linarith only [e1]) (by rw [hqR]; linarith only [e2])
        have hp := lt_of_lt_of_le (by positivity) hS
        refine ⟨?_, zetaR_big h1 (by rw [abs_of_pos hp]; exact hS)⟩
        rw [hr, infOf32, ite_eq_right (not_lt.2 (zetaR_sign_pos hs0 hp).le)]
      · rw [ite_eq_right hs] at hr
        have e1 : (2 : ℝ) ^ 18 + 1 ≤ e := by exact_mod_cast (by omega : 2 ^ 18 + 1 ≤ e)
        have e2 : (e : ℝ) ≤ 2 ^ 19 - 1 := by
          have : (e : ℝ) + 1 ≤ 2 ^ 19 := by exact_mod_cast (by omega : e + 1 ≤ 2 ^ 19)
          linarith only [this]
        have hS := sin_mid (s := F32.val x - 2) (t := q / 2 ^ 24 - 2) (a := a) (by rw [hX]; ring)
          (by rw [hqR]; linarith only [e1]) (by rw [hqR]; linarith only [e2])
        have hp := lt_of_lt_of_le (by positivity) hS
        have hn : Real.sin (Real.pi * F32.val x / 2) < 0 := by rw [sin_shift]; linarith only [hp]
        refine ⟨?_, zetaR_big h1 (by rw [sin_shift, abs_neg, abs_of_pos hp]; exact hS)⟩
        rw [hr, infOf32, ite_eq_left (zetaR_sign_neg hs0 hn)]
  · left
    have h2 : (2 : ℝ) ^ 25 ≤ -F32.val x := by
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x4c000000 ∨
        0x4c000000 < ExecFloat.Binary.toNatBits x % 2 ^ 31) with h | h
      · exact (hc.2.1 h).ge
      · exact (hc.2.2 h).le
    refine ⟨?_, ?_⟩
    · obtain ⟨k, hk⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 25 (by
        rw [abs_of_neg (by linarith only [h1])]; exact_mod_cast h2)
      refine even_of (2 * k) ?_
      rw [hk]; push_cast; norm_num; ring
    · show farF _ _ = _
      unfold farF
      rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
      rfl

end Mathri.Special.RiemannZeta
