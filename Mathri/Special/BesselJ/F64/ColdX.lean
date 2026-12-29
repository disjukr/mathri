/-
**The cold path** of the binary64 `j0`, `j1`, `y0`, `y1` for large `x`, next to a zero of the sine: the reduction with 157 bits, the
phase as a pair (`ColdP`), the sine of a small pair (`ColdS`), then the amplitude and the scaling as in the fast path (`far_amp`).
-/
module

public import Mathri.Special.BesselJ.F64.ColdS
public import Mathri.Special.BesselJ.F64.FarX
import Mathri.Sin.F64.PHR
import Mathri.Sin.F64.NoFma.PHR
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR
open Mathri.F64 Mathri.Sin Mathri.NoFma Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 Mathri.Special.BesselI.F32

set_option exponentiation.threshold 2000
set_option linter.constructorNameAsVariable false

/-- The reduction of `x`, with `off·π/128` added. -/
def cRed (off : ℕ) (x : Binary64) : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 := phC (BitVec.ofNat 64 (off * 2 ^ 56)) (wd x &&& 0x7fffffffffffffff#64)

/-- The sine from the index and the chunks `c` of the reduction and the pair `Y`, next to its zeros. -/
def coldC (b : Bool) (cs : List (ℕ × ℕ)) (c : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64) (Y : Binary64 × Binary64) : Binary64 × Binary64 :=
  let s := coldS b ((cProg cs).run b [svP (cvt64F c.2.1) (cvt64F c.2.2.1) (cvt64F c.2.2.2), Y])
  if 128 ≤ c.1.toNat then (-s.1, -s.2) else s

/-- The sine of `x + φ(x) + off·π/128` as a pair, next to its zeros. -/
def coldW (b : Bool) (cs : List (ℕ × ℕ)) (off : ℕ) (x : Binary64) (Y : Binary64 × Binary64) : Binary64 × Binary64 := coldC b cs (cRed off x) Y

/-- The value. -/
def coldX (b : Bool) (D : FarC) (cs : List (ℕ × ℕ)) (off : ℕ) (x : Binary64) : Binary64 :=
  let B := bF (wd x)
  let y := d64 0x3ff0000000000000 / B
  let Y := y * pF 5 (kW (wd x))
  let v := farV b (ampF b B y D.c (ampC b D.c D.cl D.bt (Y * Y))) (coldW b cs off x (Y, Y * rsE b B y (d64 0x3ff0000000000000)))
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - kW (wd x) >>> 1).toNat

private theorem idx (off c : ℕ) (_ : off < 256) (_ : c < 2 ^ 64) :
    (((c + off * 2 ^ 56) % 2 ^ 64 + 2 ^ 55) % 2 ^ 64) / 2 ^ 56 = ((c + 2 ^ 55) % 2 ^ 64 / 2 ^ 56 + off) % 256 := by omega

private theorem chunk1 (P0 P1 P2 : BitVec 64) : (d1Chunks P0 P1 P2).1.toNat = (P2.toNat + 2 ^ 55) % 2 ^ 64 / 2 ^ 56 := by
  unfold d1Chunks
  simp only []
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
  have : (P2.toNat + (36028797018963968#64).toNat) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  rw [Nat.mod_eq_of_lt (by omega)]; rfl

/-- The index is that of the fast path. -/
theorem cRed_idx {off : ℕ} (ho : off < 256) (x : Binary64) : (cRed off x).1.toNat = farI off x := by
  have e : (nfPHR x).1 = (d1PHI (wd x &&& 0x7fffffffffffffff#64)).1 := rfl
  unfold cRed farI phC
  rw [e]
  unfold d1PHI
  simp only []
  rw [chunk1, chunk1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off * 2 ^ 56 < 2 ^ 64)]
  exact idx off _ ho (BitVec.isLt _)

/-- The reduction. -/
theorem cRed_spec {off : ℕ} (ho : off < 256) {x : Binary64} (fx : Fin64 x) (hx : 1 ≤ val x) {X : Binary64 × Binary64}
    (hX : X = svP (cvt64F (cRed off x).2.1) (cvt64F (cRed off x).2.2.1) (cvt64F (cRed off x).2.2.2)) :
    Fin64 X.1 ∧ Fin64 X.2 ∧ ∃ (K : ℤ) (V ε : ℝ), ((farI off x : ℕ) : ℤ) = K % 256 ∧ |ε| ≤ 1 / 2 ^ 130 ∧ |V| ≤ 1 / 2 + 1 / 2 ^ 105 ∧
      |val X.2| ≤ 129 / 2 ^ 60 * |V| + 1 / 2 ^ 103 ∧ |val X.1 + val X.2 - V| ≤ 33 / 2 ^ 111 * |V| + 1 / 2 ^ 156 ∧
      (V + ε) * (Real.pi / 128) = val x + off * Real.pi / 128 - K * Real.pi / 128 := by
  have x0 : 0 < val x := by linarith only [hx]
  obtain ⟨hE1, hE2, habs⟩ := nf_word fx (by rw [abs_of_pos x0]; exact le_trans (by norm_num) hx)
  rw [abs_of_pos x0] at habs
  have ew : (wd x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    unfold wd
    rw [BitVec.toNat_ofNat]; omega
  have h1 : (wd x &&& 0x7fffffffffffffff#64).toNat / 2 ^ 52 = ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 := by rw [ew]; omega
  have h2 : (wd x &&& 0x7fffffffffffffff#64).toNat % 2 ^ 52 = ExecFloat.Binary.toNatBits x % 2 ^ 52 := by rw [ew]; omega
  have k := phC_spec (ax := wd x &&& 0x7fffffffffffffff#64) (A := BitVec.ofNat 64 (off * 2 ^ 56)) (a := (off * 2 ^ 56 : ℕ))
    ⟨0, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; ring⟩ (by rw [h1]; exact hE1) (by rw [h1]; exact hE2) (X := val x) (by rw [h1, h2]; exact habs)
  dsimp only at k
  change (cRed off x).1.toNat < 256 ∧ (cRed off x).2.1.toNat < 2 ^ 53 ∧ (cRed off x).2.2.1.toNat < 2 ^ 52 ∧ (cRed off x).2.2.2.toNat < 2 ^ 52 ∧
    ∃ K ε : ℝ, (∃ i : ℤ, K = (cRed off x).1.toNat + 256 * i) ∧ 0 ≤ ε ∧ ε ≤ 1 / 2 ^ 130 ∧
      val x * (128 / Real.pi) + ((off * 2 ^ 56 : ℕ) : ℤ) / 2 ^ 56 = K + chV (cRed off x) + ε at k
  rw [cRed_idx ho] at k
  obtain ⟨k0, k1, k2, k3, K, ε, ⟨i, hK⟩, ε0, ε1, eq⟩ := k
  generalize cRed off x = c at *
  obtain ⟨f1, v1⟩ := cvt_nat k1
  obtain ⟨f2, v2⟩ := cvt_nat (k2.trans (by norm_num))
  obtain ⟨f3, v3⟩ := cvt_nat (k3.trans (by norm_num))
  obtain ⟨g1, g2, g3, g4, g5⟩ := svP_spec f1 f2 f3 v1 v2 v3 k1 k2 k3 (V := chV c) rfl
  rw [← hX] at g1 g2 g4 g5
  refine ⟨g1, g2, farI off x + 256 * i, chV c, ε, by omega, by rw [abs_of_nonneg ε0]; exact ε1, g3, g4, g5, ?_⟩
  have hπ := Real.pi_pos
  have e : chV c + ε = val x * (128 / Real.pi) + off - K := by push_cast at eq; linarith only [eq]
  rw [e, hK]; push_cast; field_simp

private theorem sin_shift {θ : ℝ} {K : ℤ} : (K % 256 = 0 → Real.sin (θ - K * Real.pi / 128) = Real.sin θ) ∧
    (K % 256 = 128 → Real.sin (θ - K * Real.pi / 128) = -Real.sin θ) := by
  constructor
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, K = 256 * m := ⟨K / 256, by omega⟩
    rw [show θ - ((256 * m : ℤ) : ℝ) * Real.pi / 128 = θ - m * (2 * Real.pi) by push_cast; ring, Real.sin_sub_int_mul_two_pi]
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, K = 256 * m + 128 := ⟨K / 256, by omega⟩
    rw [show θ - ((256 * m + 128 : ℤ) : ℝ) * Real.pi / 128 = θ - Real.pi - m * (2 * Real.pi) by push_cast; ring, Real.sin_sub_int_mul_two_pi,
      Real.sin_sub_pi]

/-- The sum against its value `W ≥ H/2^256`. -/
private theorem sum_rel (b : Bool) {c : ℕ × ℕ} {cs : List (ℕ × ℕ)} {mX mY H : ℕ} (h : coldOK (c :: cs) mX mY H = true) {X Y : Binary64 × Binary64}
    {V t ε W : ℝ} (f1 : Fin64 X.1) (f2 : Fin64 X.2) (x1 : |val X.2| ≤ 129 / 2 ^ 60 * |V| + 1 / 2 ^ 103) (x2 : |val X.1 + val X.2 - V| ≤ 33 / 2 ^ 111 * |V| + 1 / 2 ^ 156)
    (g1 : Fin64 Y.1) (g2 : Fin64 Y.2) (t0 : 0 < t) (y1 : |val Y.2| ≤ t * (38 / 2 ^ 58) + 1 / 2 ^ 300) (y2 : |val Y.1 + val Y.2 - t| ≤ t * (1 / 2 ^ 104) + 1 / 2 ^ 300)
    (hV : |V| * 2 ^ 256 ≤ mX) (ht : t * 2 ^ 256 ≤ mY) (hε : |ε| ≤ 1 / 2 ^ 130) (eW : W = (V + ε) * (Real.pi / 128) + t * hornR (c :: cs) (t * t))
    (hW : (H : ℝ) ≤ |W| * 2 ^ 256) :
    Fin64 ((cProg (c :: cs)).run b [X, Y]).1 ∧ Fin64 ((cProg (c :: cs)).run b [X, Y]).2 ∧ |val ((cProg (c :: cs)).run b [X, Y]).2| ≤ 1 / 16 * |W| ∧
      |val ((cProg (c :: cs)).run b [X, Y]).1 + val ((cProg (c :: cs)).run b [X, Y]).2 - W| ≤ 18 / 2 ^ 59 * |W| := by
  obtain ⟨p1, p2, p3, p4⟩ := coldOK_spec b h f1 f2 x1 x2 g1 g2 t0 y1 y2 hV ht hε
  rw [← eW] at p4
  have q0 : (0 : ℝ) < 2 ^ 256 := by positivity
  generalize (2 : ℝ) ^ 256 = N at *
  exact ⟨p1, p2, le_of_mul_le_mul_right (by linarith only [p3, hW]) q0, le_of_mul_le_mul_right (by linarith only [p4, hW]) q0⟩

/-- `V` near a zero. -/
private theorem v_small {V ε φ W p N : ℝ} {mX mF M : ℝ} (hN : 0 < N) (hW : W = (V + ε) * (p / 128) + φ) (hp : 3.1415 ≤ p) (hε : |ε| * N ≤ M / 10000)
    (hs : |W| * N ≤ M) (hF : |φ| * N ≤ mF) (h3 : (mF + M) * 163 ≤ 4 * mX) (h0 : 0 ≤ mF) (hM : 0 ≤ M) : |V| * N ≤ mX := by
  have a := abs_sub W φ
  rw [show W - φ = (V + ε) * (p / 128) by rw [hW]; ring, abs_mul, abs_of_pos (by linarith only [hp] : 0 < p / 128)] at a
  have a' := mul_le_mul_of_nonneg_left (show (3.1415 : ℝ) / 128 ≤ p / 128 by linarith only [hp]) (abs_nonneg (V + ε))
  have b := abs_sub (V + ε) ε
  rw [add_sub_cancel_right] at b
  have a := mul_le_mul_of_nonneg_right (a'.trans a) hN.le
  have b := mul_le_mul_of_nonneg_right b hN.le
  norm_num at a hε h3 ⊢
  linarith only [a, b, hs, hF, h3, hε, h0, hM]

private theorem p186 : (2 : ℝ) ^ 186 = 1 / 2 ^ 70 * 2 ^ 256 := by norm_num

/-- `coldB` on real numbers. -/
private theorem coldB_real {cs : List (ℕ × ℕ)} {mX mY mF H : ℕ} (h : coldB cs mX mY mF H = true) :
    ((mF : ℝ) + 1 / 2 ^ 20 * 2 ^ 256) * 163 ≤ 4 * mX ∧ 1 / 2 ^ 70 * 2 ^ 256 ≤ (H : ℝ) ∧ 100000 * (mF : ℝ) ≤ 853 * 2 ^ 256 := by
  unfold coldB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have h1 := (Nat.cast_le (α := ℝ)).2 (of_decide_eq_true h.1.1.2)
  have h2 := (Nat.cast_le (α := ℝ)).2 (of_decide_eq_true h.1.2)
  have h3 := of_decide_eq_true h.2
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, h20_eq] at h1
  rw [Nat.cast_pow, Nat.cast_ofNat, p186] at h2
  exact ⟨h1, h2, by exact_mod_cast h3⟩

theorem coldC_eq (b : Bool) (cs : List (ℕ × ℕ)) (c : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64) (Y : Binary64 × Binary64) : coldC b cs c Y =
    if 128 ≤ c.1.toNat then (-(coldS b ((cProg cs).run b [svP (cvt64F c.2.1) (cvt64F c.2.2.1) (cvt64F c.2.2.2), Y])).1,
      -(coldS b ((cProg cs).run b [svP (cvt64F c.2.1) (cvt64F c.2.2.1) (cvt64F c.2.2.2), Y])).2)
    else coldS b ((cProg cs).run b [svP (cvt64F c.2.1) (cvt64F c.2.2.1) (cvt64F c.2.2.2), Y]) := rfl

/-- **The sine pair**, for the angle `θ` reduced by `c`. -/
theorem coldC_spec (b : Bool) {rd : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64} {X : Binary64 × Binary64}
    (hX : X = svP (cvt64F rd.2.1) (cvt64F rd.2.2.1) (cvt64F rd.2.2.2)) {K : ℤ} {V ε θ : ℝ} (f1 : Fin64 X.1) (f2 : Fin64 X.2)
    (hK : ((rd.1.toNat : ℕ) : ℤ) = K % 256) (hk : rd.1.toNat % 128 = 0) (hε : |ε| ≤ 1 / 2 ^ 130) (hV : |V| ≤ 1 / 2 + 1 / 2 ^ 105)
    (x1 : |val X.2| ≤ 129 / 2 ^ 60 * |V| + 1 / 2 ^ 103) (x2 : |val X.1 + val X.2 - V| ≤ 33 / 2 ^ 111 * |V| + 1 / 2 ^ 156)
    (eV : (V + ε) * (Real.pi / 128) = θ - K * Real.pi / 128) {c : ℕ × ℕ}
    {cs : List (ℕ × ℕ)} {mX mY mF H : ℕ} (h : coldB (c :: cs) mX mY mF H = true) {Y : Binary64 × Binary64} {t φ : ℝ} (hφ : φ = t * hornR (c :: cs) (t * t))
    (g1 : Fin64 Y.1) (g2 : Fin64 Y.2) (t0 : 0 < t) (y1 : |val Y.2| ≤ t * (38 / 2 ^ 58) + 1 / 2 ^ 300) (y2 : |val Y.1 + val Y.2 - t| ≤ t * (1 / 2 ^ 104) + 1 / 2 ^ 300)
    (hY : t * 2 ^ 256 ≤ mY) (hF : |φ| * 2 ^ 256 ≤ mF)
    (hd : ∀ K : ℤ, K % 128 = 0 → (H : ℝ) ≤ |θ + φ - K * Real.pi / 128| * 2 ^ 256) {S : ℝ}
    (hS : S = Real.sin (θ + φ)) {W' : Binary64 × Binary64} (hW' : W' = coldC b (c :: cs) rd Y) :
    Fin64 W'.1 ∧ Fin64 W'.2 ∧ |val W'.1 + val W'.2 - S| ≤ 39 / 2 ^ 60 * |S| ∧ |val W'.2| ≤ 1 / 2 ^ 7 * |S| ∧ (H : ℝ) ≤ 2 * |S| * 2 ^ 256 := by
  obtain ⟨h3, h4, h5⟩ := coldB_real h
  unfold coldB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩ := h
  rw [coldC_eq, ← hX] at hW'
  have hd := hd K (by omega)
  have sK := sin_shift (θ := θ + φ) (K := K)
  rw [← hS] at sK
  obtain ⟨W, hW⟩ : ∃ W, W = (V + ε) * (Real.pi / 128) + φ := ⟨_, rfl⟩
  have eW : θ + φ - K * Real.pi / 128 = W := by rw [hW, eV]; ring
  rw [eW] at hd sK
  have hV2 : |V| * 2 ^ 256 ≤ (mHalf : ℝ) := by
    rw [mHalf_eq]
    refine mul_le_mul_of_nonneg_right (hV.trans ?_) (by positivity); norm_num
  have s1 := fun hV' => sum_rel b h1 f1 f2 x1 x2 g1 g2 t0 y1 y2 hV' hY hε (hφ ▸ hW) hd
  have s2 := sum_rel b h2 f1 f2 x1 x2 g1 g2 t0 y1 y2 hV2 hY hε (hφ ▸ hW)
  rw [h20_eq] at s2
  have hε' : |ε| * 2 ^ 256 ≤ 1 / 2 ^ 20 * 2 ^ 256 / 10000 := by
    refine (mul_le_mul_of_nonneg_right hε (by positivity)).trans ?_
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  clear f1 f2 x1 x2 g1 g2 t0 y1 y2 hY eW eV hV2 h1 h2 hφ hS
  have q0 : (0 : ℝ) < 2 ^ 256 := by positivity
  generalize (2 : ℝ) ^ 256 = N at *
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have vs := fun hs => v_small q0 hW hπ1.le hε' hs hF h3 (Nat.cast_nonneg mF) (by positivity)
  have hW1 : |W| ≤ 1 / 48 := by
    rw [hW]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 128)]
    have a := mul_le_mul ((abs_add_le V ε).trans (add_le_add hV hε)) (show Real.pi / 128 ≤ 3.1416 / 128 by linarith only [hπ2]) (by positivity) (by positivity)
    have b : |φ| ≤ 853 / 100000 := le_of_mul_le_mul_right (by linarith only [hF, h5]) q0
    norm_num at a ⊢; linarith only [a, b]
  have hW0 : 1 / 2 ^ 90 ≤ |W| := le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_right (by norm_num) q0.le).trans (h4.trans hd)) q0
  generalize (cProg (c :: cs)).run b [X, Y] = w at *
  obtain ⟨p1, p2, p3, p4⟩ : Fin64 w.1 ∧ Fin64 w.2 ∧ |val w.2| ≤ 1 / 16 * |W| ∧ |val w.1 + val w.2 - W| ≤ 18 / 2 ^ 59 * |W| := by
    rcases le_or_gt |W| (1 / 2 ^ 20) with hs | hs
    · exact s1 (vs (mul_le_mul_of_nonneg_right hs q0.le))
    · exact s2 (mul_le_mul_of_nonneg_right hs.le q0.le)
  obtain ⟨r1, r2, r3, r4⟩ := coldS_spec b p1 p2 hW0 hW1 p3 p4
  have sW : 1 / 2 * |W| ≤ |Real.sin W| := by
    have a := Real.mul_abs_le_abs_sin (x := W) (hW1.trans (by linarith only [hπ1]))
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg W)) a
    rw [le_div_iff₀ Real.pi_pos]; linarith only [hπ2]
  have fin : (H : ℝ) ≤ 2 * |Real.sin W| * N := by
    have := mul_le_mul_of_nonneg_right sW q0.le
    linarith only [this, hd]
  rcases (by omega : K % 256 = 0 ∨ K % 256 = 128) with hK0 | hK0
  · rw [ite_eq_right (by omega)] at hW'
    rw [hW', ← sK.1 hK0]
    exact ⟨r1, r2, r3, r4, fin⟩
  · rw [ite_eq_left (by omega)] at hW'
    have e := sK.2 hK0
    rw [hW']
    dsimp only
    rw [show S = -Real.sin W by rw [e, neg_neg], val_neg r1, val_neg r2, abs_neg, abs_neg,
      show -val (coldS b w).1 + -val (coldS b w).2 - -Real.sin W = -(val (coldS b w).1 + val (coldS b w).2 - Real.sin W) by ring, abs_neg]
    exact ⟨neg_fin r1, neg_fin r2, r3, r4, fin⟩

theorem coldW_spec (b : Bool) {off : ℕ} (ho : off < 256) {x : Binary64} (fx : Fin64 x) (hx : 1 ≤ val x) (hk : farI off x % 128 = 0) {c : ℕ × ℕ}
    {cs : List (ℕ × ℕ)} {mX mY mF H : ℕ} (h : coldB (c :: cs) mX mY mF H = true) {Y : Binary64 × Binary64} {t φ : ℝ} (hφ : φ = t * hornR (c :: cs) (t * t))
    (g1 : Fin64 Y.1) (g2 : Fin64 Y.2) (t0 : 0 < t) (y1 : |val Y.2| ≤ t * (38 / 2 ^ 58) + 1 / 2 ^ 300) (y2 : |val Y.1 + val Y.2 - t| ≤ t * (1 / 2 ^ 104) + 1 / 2 ^ 300)
    (hY : t * 2 ^ 256 ≤ mY) (hF : |φ| * 2 ^ 256 ≤ mF)
    (hd : ∀ K : ℤ, K % 128 = 0 → (H : ℝ) ≤ |val x + φ + off * Real.pi / 128 - K * Real.pi / 128| * 2 ^ 256) {S : ℝ}
    (hS : S = Real.sin (val x + φ + off * Real.pi / 128)) {W' : Binary64 × Binary64} (hW' : W' = coldW b (c :: cs) off x Y) :
    Fin64 W'.1 ∧ Fin64 W'.2 ∧ |val W'.1 + val W'.2 - S| ≤ 39 / 2 ^ 60 * |S| ∧ |val W'.2| ≤ 1 / 2 ^ 7 * |S| ∧ (H : ℝ) ≤ 2 * |S| * 2 ^ 256 := by
  obtain ⟨f1, f2, K, V, ε, hK, hε, hV, x1, x2, eV⟩ := cRed_spec ho fx hx rfl
  rw [show val x + φ + off * Real.pi / 128 = val x + off * Real.pi / 128 + φ by ring] at hd hS
  rw [← cRed_idx ho] at hK hk
  exact coldC_spec b rfl f1 f2 hK hk hε hV x1 x2 eV h hφ g1 g2 t0 y1 y2 hY hF hd hS hW'

/-- The scaled product for the pair `W`. -/
def ampX (b : Bool) (D : FarC) (x : Binary64) (W : Binary64 × Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (farV b (ampF b (bF (wd x)) (d64 0x3ff0000000000000 / bF (wd x)) D.c
    (ampC b D.c D.cl D.bt (d64 0x3ff0000000000000 / bF (wd x) * pF 5 (kW (wd x)) * (d64 0x3ff0000000000000 / bF (wd x) * pF 5 (kW (wd x)))))) W)) -
    kW (wd x) >>> 1).toNat

/-- The pair of `32/x`. -/
def yX (b : Bool) (x : Binary64) : Binary64 × Binary64 :=
  (d64 0x3ff0000000000000 / bF (wd x) * pF 5 (kW (wd x)), d64 0x3ff0000000000000 / bF (wd x) * pF 5 (kW (wd x)) *
    rsE b (bF (wd x)) (d64 0x3ff0000000000000 / bF (wd x)) (d64 0x3ff0000000000000))

theorem coldX_eq (b : Bool) (D : FarC) (cs : List (ℕ × ℕ)) (off : ℕ) (x : Binary64) : coldX b D cs off x = ampX b D x (coldW b cs off x (yX b x)) := rfl

theorem yX_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x) :
    Fin64 (yX b x).1 ∧ Fin64 (yX b x).2 ∧ |val (yX b x).2| ≤ 32 / val x * (38 / 2 ^ 58) + 1 / 2 ^ 300 ∧
      |val (yX b x).1 + val (yX b x).2 - 32 / val x| ≤ 32 / val x * (1 / 2 ^ 104) + 1 / 2 ^ 300 := by
  have x0 : 0 < val x := by linarith only [hx]
  have t0 : 0 < 32 / val x := by positivity
  have t1 : 32 / val x ≤ 8 / 11 := by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx]
  obtain ⟨k, hk5, eK, fB, vB, B1, B4, fy, ey', -, -, fY, vY', r9⟩ := far_base b fx hx
  obtain ⟨f1, v1⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨f, by rw [show d64 0x3ff0000000000000 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 from rfl, v]; norm_num⟩
  have B0 : 0 < val (bF (wd x)) := by linarith only [B1]
  have hr : |1 - val (bF (wd x)) * val (d64 0x3ff0000000000000 / bF (wd x))| ≤ 9 / 16 / 2 ^ 52 := by rw [abs_sub_comm]; exact r9
  obtain ⟨fe, ee⟩ := rsE_near b fB fy f1 v1 (by rw [abs_of_pos B0]; exact B4.le) (by
    have r0 : 1 / val (bF (wd x)) ≤ 1 := by rw [div_le_one B0]; exact B1
    have := abs_le_of_sub ey'
    rw [abs_of_pos (by positivity : 0 < 1 / val (bF (wd x)))] at this
    linarith only [this, r0]) hr
  exact ⟨fY, yP_spec fY fe t0 t1 (r := 1 - val (bF (wd x)) * val (d64 0x3ff0000000000000 / bF (wd x))) (by rw [vY']; ring) hr ee⟩

theorem ampX_spec (b : Bool) {D : FarC} {C A : ℝ} (O : FarCOK D C A) (hC0 : 1 / 4 ≤ C) (hC1 : C ≤ 1) {x : Binary64} (fx : Fin64 x)
    (hx : 44 ≤ val x) {W : Binary64 × Binary64} {S G δ ρ : ℝ} (w1 : Fin64 W.1) (w2 : Fin64 W.2) (wS : 1 / 2 ^ 71 ≤ |S|) (S1 : |S| ≤ 1)
    (we : |val W.1 + val W.2 - S| ≤ δ * |S|) (wl : |val W.2| ≤ 1 / 2 ^ 6 * (63 / 64 * |S|)) (δ0 : 0 ≤ δ) (ρ0 : 0 ≤ ρ) (hδ : δ + 2 * ρ ≤ 24 / 2 ^ 59)
    (hG : |G - C / √(val x) * amp D.bt (32 / val x) * S| ≤ ρ * (C / √(val x) * amp D.bt (32 / val x) * |S|)) :
    Fin64 (ampX b D x W) ∧ |val (ampX b D x W) - G| ≤ ulp G :=
  far_amp b O hC0 hC1 fx hx w1 w2 wS S1 we wl δ0 ρ0 hδ hG

/-- **The cold path.** -/
theorem coldX_spec (b : Bool) {D : FarC} {C A : ℝ} (O : FarCOK D C A) (hC0 : 1 / 4 ≤ C) (hC1 : C ≤ 1) {off : ℕ} (ho : off < 256) {x : Binary64}
    (fx : Fin64 x) (hx : 44 ≤ val x) (hk : farI off x % 128 = 0) {c : ℕ × ℕ} {cs : List (ℕ × ℕ)} {mX mY mF H : ℕ} (h : coldB (c :: cs) mX mY mF H = true)
    {φ : ℝ} (hφ : φ = 32 / val x * hornR (c :: cs) (32 / val x * (32 / val x))) (hY : 32 / val x * 2 ^ 256 ≤ mY) (hF : |φ| * 2 ^ 256 ≤ mF)
    (hd : ∀ K : ℤ, K % 128 = 0 → (H : ℝ) ≤ |val x + φ + off * Real.pi / 128 - K * Real.pi / 128| * 2 ^ 256) {G : ℝ}
    (hG : ∀ S : ℝ, S = Real.sin (val x + φ + off * Real.pi / 128) → (H : ℝ) ≤ 2 * |S| * 2 ^ 256 →
      |G - C / √(val x) * amp D.bt (32 / val x) * S| ≤ 9 / 2 ^ 61 * (C / √(val x) * amp D.bt (32 / val x) * |S|)) :
    Fin64 (coldX b D (c :: cs) off x) ∧ |val (coldX b D (c :: cs) off x) - G| ≤ ulp G := by
  have x0 : 0 < val x := by linarith only [hx]
  have h4 := (coldB_real h).2.1
  obtain ⟨fY, fq, q1, q2⟩ := yX_spec b fx hx
  obtain ⟨w1, w2, w3, w4, w5⟩ := coldW_spec b ho fx (by linarith only [hx]) hk h hφ fY fq (by positivity) q1 q2 hY hF hd rfl rfl
  have a0 := abs_nonneg (Real.sin (val x + φ + off * Real.pi / 128))
  have q0 : (0 : ℝ) < 2 ^ 256 := by positivity
  have h7 : 1 / 2 ^ 71 ≤ |Real.sin (val x + φ + off * Real.pi / 128)| := le_of_mul_le_mul_right (by linarith only [w5, h4]) q0
  rw [coldX_eq]
  exact ampX_spec b O hC0 hC1 fx hx (δ := 39 / 2 ^ 60) (ρ := 9 / 2 ^ 61) w1 w2 h7 (Real.abs_sin_le_one _) w3 (by linarith only [w4, a0])
    (by norm_num) (by norm_num) (by norm_num) (hG _ rfl w5)

end Mathri.Special.BesselJ.F64
