/-
The factor in front of the forms of the binary64 `betainc_reg`: `T = X^a·Y^B/(B·B(A, B))` as `2^E·G`, with `E = a·log2 X + B·log2 S - K·w`, `S = l·Y`,
`w = B - c - 1/2`, in pairs (`frE`, `frD`), within `ggRho c + 40` thousandths of `2^-53` (`frD_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.GGF
public import Mathri.Special.BetaincReg.F64.LogExp
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.Real.Log2
import Mathri.Real.Exp2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Tab.KC FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `B - c - 1/2`, `C` the double `c`. -/
def frW (C B : Binary64) : Binary64 := B - C - d64 0x3fe0000000000000

/-- The exponent. -/
def frE (b : Bool) (c : ℕ) (C a B : Binary64) (lx lS : Pair) : Pair :=
  pAd2 (pAd2 (pMulD b lx a) (pMulD b lS B)) (pMulD b (d64 (kcH.getD c 0).toNat, d64 (kcL.getD c 0).toNat) (-frW C B))

/-- `1/l²` from the pair `l`. -/
def nP (b : Bool) (l : Pair) : Pair := pDivN b (d64 0x3ff0000000000000, d64 0) (pMul b l l)

/-- `nP` with `l` at most `2^300`: the square does not overflow, and above that no term of the program sees `1/l²`. -/
def nC (b : Bool) (l : Pair) : Pair := nP b (if l.1 < d64 0x52b0000000000000 then l else (d64 0x52b0000000000000, d64 0))

/-- `(v.1 + v.2)·2^(v.3 - 2048)`. -/
noncomputable def frD (b : Bool) (c : ℕ) (C B n nl : Binary64) (E : Pair) : Binary64 × Binary64 × BitVec 64 :=
  let D := xp2 b E
  let v := pMul b (D.1, D.2.1) (ggF b c C B n nl)
  (v.1, v.2, D.2.2)

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem P {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- The words of `K`. -/
theorem kc_ok {c : ℕ} (hc : c < 8) : Da 0 (d64 (kcH.getD c 0).toNat, d64 (kcL.getD c 0).toNat) (kcV c) ∧ 0 ≤ kcV c ∧ kcV c ≤ 3 ∧
    (c = 0 → kcV c = 0) := by
  have k : ∀ c < 8, ivOK (kcH.getD c 0) = true ∧ ivOK (kcL.getD c 0) = true ∧ |iv (kcL.getD c 0)| * 2 ^ 50 ≤ iv (kcH.getD c 0) ∧
      iv (kcH.getD c 0) * 32 ≤ 93 * 2 ^ 130 ∧ (c = 0 → iv (kcH.getD c 0) = 0) := by decide +kernel
  obtain ⟨k1, k2, k3, k4, k5⟩ := k c hc
  have v1 := ivOK_spec k1
  have v2 := ivOK_spec k2
  have k3' : |(iv (kcL.getD c 0) : ℝ)| * 2 ^ 50 ≤ iv (kcH.getD c 0) := by exact_mod_cast k3
  have k4' : (iv (kcH.getD c 0) : ℝ) * 32 ≤ 93 * 2 ^ 130 := by exact_mod_cast k4
  have k5' : c = 0 → (iv (kcH.getD c 0) : ℝ) = 0 := fun h => by exact_mod_cast k5 h
  have f1 := (of_decodes k1).1
  have f2 := (of_decodes k2).1
  rw [v1] at k3' k4' k5'
  rw [v2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 130)] at k3'
  unfold kcV
  change Fin64 (d64 (kcH.getD c 0).toNat) at f1
  change Fin64 (d64 (kcL.getD c 0).toNat) at f2
  generalize d64 (kcH.getD c 0).toNat = h at *
  generalize d64 (kcL.getD c 0).toNat = l at *
  have k3'' : |val l| * 2 ^ 50 ≤ val h := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 130)
    linarith only [k3']
  have h0 : 0 ≤ val h := le_trans (by positivity) k3''
  have h1 : val h ≤ 93 / 32 := by linarith only [k4']
  have l1 := abs_le.1 (show |val l| ≤ val h / 2 ^ 50 by rw [le_div_iff₀ (by positivity)]; exact k3'')
  refine ⟨⟨f1, f2, ?_, by simp⟩, by linarith only [l1.1, h0], by linarith only [l1.2, h1], fun hc0 => ?_⟩
  · show |val l| ≤ |val h| / _
    rw [abs_of_nonneg h0, le_div_iff₀ (by positivity)]; exact k3''
  · have e : val h = 0 := by linarith only [k5' hc0]
    rw [e] at l1 ⊢
    linarith only [l1.1, l1.2]

/-- A double from `1` on is a multiple of `2^-52`. -/
private theorem mul52 {v : ℝ} (h : OnGrid v) (h1 : 1 ≤ v) : ∃ m : ℤ, v = m * 2 ^ (-52 : ℤ) := by
  obtain ⟨m, e, rfl, hm, -⟩ := h
  have he : -52 ≤ e := by
    by_contra h
    have h' : (2 : ℝ) ^ e ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hm' : (m : ℝ) ≤ 2 ^ 53 := by exact_mod_cast (le_abs_self m).trans hm.le
    have hm2 : (m : ℝ) < 2 ^ 53 := by exact_mod_cast (le_abs_self m).trans_lt hm
    have p : (0 : ℝ) < 2 ^ e := by positivity
    have q := mul_lt_mul_of_pos_right hm2 p
    have r := mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    norm_num at r h1 q
    linarith only [q, r, h1]
  refine ⟨m * 2 ^ (e + 52).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (by omega)]
  congr 2; ring

private theorem w_ok {C B : Binary64} {c : ℕ} (hc : c < 8) (fC : Fin64 C) (hC : val C = c) (fB : Fin64 B) (B0 : 0 < val B) (cB : c ≤ val B)
    (Bc : val B < c + 1) : Fin64 (frW C B) ∧ |val (frW C B)| ≤ 1 ∧ (1 ≤ c → val (frW C B) = val B - c - 1 / 2) := by
  obtain ⟨f0, v0⟩ := subC_ok hc fC hC fB B0 cB Bc
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at v1
  have a : |val B - c - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [cB], by linarith only [Bc]⟩
  obtain ⟨f2, -, e2⟩ := op_sub f0 f1 (by rw [v0, v1]; exact a.trans (by norm_num))
  rw [v0, v1] at e2
  refine ⟨f2, ?_, fun h => ?_⟩
  · have := abs_add_le (val (B - C - d64 0x3fe0000000000000) - (val B - c - 1 / 2)) (val B - c - 1 / 2)
    rw [sub_add_cancel] at this
    unfold frW
    norm_num at e2 a this ⊢; linarith only [this, e2, a]
  · obtain ⟨m, hm⟩ := mul52 (onGrid_val fB) (le_trans (by exact_mod_cast h) cB)
    have g : val B - c - 1 / 2 = ((m - c * 2 ^ 52 - 2 ^ 51 : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by rw [hm]; push_cast; norm_num; ring
    have k : |m - c * 2 ^ 52 - 2 ^ 51| ≤ 2 ^ 53 := by
      have : |((m - c * 2 ^ 52 - 2 ^ 51 : ℤ) : ℝ)| ≤ 2 ^ 53 := by
        rw [g, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-52 : ℤ))] at a
        norm_num at a ⊢; linarith only [a]
      exact_mod_cast this
    have := (Mathri.F64.sub_ex f0 f1 (by rw [v0, v1, g]; exact onGrid_of_int_le _ _ k (by norm_num)) (by rw [v0, v1]; exact a.trans (by norm_num))).2
    rw [v0, v1] at this; exact this

/-- A product with a double of any size, of a pair of any error. -/
theorem mulD_all (b : Bool) {p : Pair} {X e : ℝ} {z : Binary64} (hp : Da e p X) (fz : Fin64 z) (z0 : 0 < val z) (z1 : val z ≤ 2 ^ 834)
    (hX : 1 / 2 ^ 885 ≤ |X|) (hX2 : |X| ≤ 2 ^ 12) (he : e ≤ |X| / 2 ^ 60) (h : |X| * val z ≤ 2 ^ 22) :
    Da (e * val z + 1 / 2 ^ 70) (pMulD b p z) (X * val z) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = val p.1 + val p.2 := ⟨_, rfl⟩
  have s := hp.self
  have d := hp.err
  rw [← hY] at s d
  have y1 : |Y| ≤ 2 * |X| := by
    have := abs_sub_abs_le_abs_sub Y X; linarith only [this, d, he, abs_nonneg X]
  have y2 : |X| ≤ 2 * |Y| := by
    have := abs_sub_abs_le_abs_sub X Y; rw [abs_sub_comm] at this; linarith only [this, d, he, abs_nonneg X]
  have az := abs_of_pos z0
  have yz : |Y * val z| ≤ 2 ^ 23 := by
    rw [abs_mul, az]; have := mul_le_mul_of_nonneg_right y1 z0.le; linarith only [this, h]
  have big : (2 : ℝ) ^ 23 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have key : Da (1 / 2 ^ 70) (pMulD b p z) (Y * val z) := by
    rcases le_total (val z) (2 ^ 700) with k | k
    · have B7 : (2 : ℝ) ^ 13 ≤ 2 ^ 700 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      refine (pMulD_wide b s fz (M := 2 ^ 700) (one_le_pow₀ (by norm_num)) le_rfl (by linarith only [y1, hX2, B7]) (by rw [az]; exact k) (yz.trans big)).mono ?_
      have : (2 : ℝ) ^ 700 / 2 ^ 870 ≤ 1 / 2 ^ 80 := by norm_num
      linarith only [yz, this]
    · have k1 : 1 ≤ val z := le_trans (one_le_pow₀ (by norm_num)) k
      have r1 : Rg Y := ⟨by linarith only [y2, hX, (by norm_num : (1 : ℝ) / 2 ^ 890 * 2 ≤ 1 / 2 ^ 885)], by
        have : (2 : ℝ) ^ 13 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        linarith only [y1, hX2, this]⟩
      have r2 : Rg (val z) := ⟨by rw [az]; exact le_trans (by norm_num) k1, by rw [az]; exact z1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩
      have r3 : Rg (Y * val z) := ⟨by
        rw [abs_mul, az]; exact r1.lo.trans (le_mul_of_one_le_right (abs_nonneg _) k1), yz.trans big⟩
      refine Da.mono (Dw.mulD b s fz (by norm_num) r1 r2 r3).1 ?_
      linarith only [yz]
  refine (key.to (Y := X * val z) (F := e * val z) ?_).mono (by linarith only)
  rw [← sub_mul, abs_mul, az]; exact mul_le_mul_of_nonneg_right d z0.le

/-- **The exponent.** -/
theorem frE_spec (b : Bool) {c : ℕ} {C a B : Binary64} {lx lS : Pair} {X S e : ℝ} (hc : c < 8) (fC : Fin64 C) (hC : val C = c) (fB : Fin64 B)
    (B0 : 0 < val B) (cB : c ≤ val B) (Bc : val B < c + 1) (fa : Fin64 a) (a0 : 0 < val a) (a1 : val a ≤ 2 ^ 834) (hx : Da e lx X)
    (hX : 1 / 2 ^ 885 ≤ |X|) (hX2 : |X| ≤ 2 ^ 12) (he : e ≤ |X| / 2 ^ 60) (h : |X| * val a ≤ 2 ^ 22) (ha : e * val a ≤ 1 / 2 ^ 59)
    (hS : Da (1 / 2 ^ 70) lS S) (hS2 : |S| ≤ 2 ^ 11) :
    Da (1 / 2 ^ 58) (frE b c C a B lx lS) (X * val a + S * val B - kcV c * (val B - c - 1 / 2)) := by
  have c7 : (c : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hc
  have m1 := mulD_all b hx fa a0 a1 hX hX2 he h
  have B8 : |val B| ≤ 8 := by rw [abs_of_pos B0]; linarith only [Bc, c7]
  have m2 : Da (1 / 2 ^ 66) (pMulD b lS B) (S * val B) := by
    have s := hS.self
    have d := hS.err
    have y : |val lS.1 + val lS.2| ≤ 2 ^ 12 := by
      have := T d hS2; rw [sub_add_cancel] at this; linarith only [this]
    refine ((pMulD_any b s fB (M := 2 ^ 12) (by norm_num) (by norm_num) y (B8.trans (by norm_num))).to (Y := S * val B) (F := 1 / 2 ^ 70 * 8) ?_).mono ?_
    · rw [← sub_mul]; exact P d B8
    · have := P y B8
      have t : (2 : ℝ) ^ 12 / 2 ^ 870 ≤ 1 / 2 ^ 80 := by norm_num
      linarith only [this, t]
  obtain ⟨k0, k1, k2, k3⟩ := kc_ok hc
  obtain ⟨w0, w1, w2⟩ := w_ok hc fC hC fB B0 cB Bc
  have m3 : Da (1 / 2 ^ 90) (pMulD b (d64 (kcH.getD c 0).toNat, d64 (kcL.getD c 0).toNat) (-frW C B)) (-(kcV c * (val B - c - 1 / 2))) := by
    have n := val_neg w0
    have y : |kcV c| ≤ 4 := by rw [abs_of_nonneg k1]; linarith only [k2]
    have w1' : |val (-frW C B)| ≤ 1 := by rw [n, abs_neg]; exact w1
    have e : kcV c * val (-frW C B) = -(kcV c * (val B - c - 1 / 2)) := by
      rw [n]
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [k3 h]; ring
      · rw [w2 h]; ring
    have := pMulD_any b (show Dw 0 _ _ from k0.mono (by simp)) (neg_fin w0) (M := 4) (by norm_num) (by norm_num) y (w1'.trans (by norm_num))
    rw [← e]
    refine this.mono ?_
    have := P y w1'
    have t : (4 : ℝ) / 2 ^ 870 ≤ 1 / 2 ^ 92 := by norm_num
    linarith only [this, t]
  have big : (2 : ℝ) ^ 23 ≤ 2 ^ 899 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b1 : |X * val a| ≤ 2 ^ 22 := by rw [abs_mul, abs_of_pos a0]; exact h
  have b2 : |S * val B| ≤ 2 ^ 11 * 8 := P hS2 B8
  have b3 : |-(kcV c * (val B - c - 1 / 2))| ≤ 4 * 1 := by
    rw [abs_neg]
    exact P (by rw [abs_of_nonneg k1]; linarith only [k2]) (abs_le.2 ⟨by linarith only [cB], by linarith only [Bc]⟩)
  have e1 := m1.E0
  have r1 := (Da.add m1 m2 (by linarith only [b1, ha, big]) (by linarith only [b2, big])).1
  have b4 := T b1 b2
  have r2 := (Da.add r1 m3 (by linarith only [b1, b2, b4, ha, big]) (by linarith only [b3, big])).1
  rw [← sub_eq_add_neg] at r2
  refine r2.mono ?_
  linarith only [b1, b2, b3, b4, ha]

/-- `nP`: the pair, its low word and its high word. -/
theorem nP_spec (b : Bool) {l : Pair} {k L : ℝ} (hl : Dw k l L) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 20) (L0 : 1 ≤ L) (L1 : L ≤ 2 ^ 301) :
    Fin64 (nP b l).1 ∧ Fin64 (nP b l).2 ∧ |val (nP b l).2| ≤ 5 / 4 / 2 ^ 53 * (1 / L ^ 2) ∧ |val (nP b l).1 + val (nP b l).2 - 1 / L ^ 2| ≤ 1 / 2 ^ 70 * (1 / L ^ 2) ∧
      |val (nP b l).1 - 1 / L ^ 2| ≤ 5 / 4 / 2 ^ 53 * (1 / L ^ 2) := by
  have LL : 1 ≤ L * L := one_le_mul_of_one_le_of_one_le L0 L0
  have LM : L * L ≤ 2 ^ 301 * 2 ^ 301 := mul_le_mul L1 L1 (by linarith only [L0]) (by positivity)
  have b1 : (1 : ℝ) / 2 ^ 890 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have b2 : (2 : ℝ) ^ 301 * 2 ^ 301 ≤ 2 ^ 890 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b3 : (2 : ℝ) ^ 301 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have rL : Rg L := ⟨by rw [abs_of_pos (by linarith only [L0])]; exact b1.trans L0, by rw [abs_of_pos (by linarith only [L0])]; exact L1.trans b3⟩
  have rM : Rg (L * L) := ⟨by rw [abs_of_pos (by linarith only [LL])]; exact b1.trans LL, by rw [abs_of_pos (by linarith only [LL])]; exact LM.trans b2⟩
  have r1 : Rg 1 := ⟨by rw [abs_one]; exact b1, by rw [abs_one]; exact one_le_pow₀ (by norm_num)⟩
  have rN : Rg (1 / (L * L)) := by
    refine ⟨?_, ?_⟩ <;> rw [abs_of_pos (by positivity)]
    · exact one_div_le_one_div_of_le (by linarith only [LL]) (LM.trans b2)
    · exact ((div_le_one (by linarith only [LL])).2 LL).trans (one_le_pow₀ (by norm_num))
  have hk' : k ≤ 2 ^ 40 := hk.trans (by norm_num)
  obtain ⟨m, -⟩ := Dw.mul b hl hl hk' hk' rL rL rM
  obtain ⟨f1, v1⟩ := d64_one
  obtain ⟨f0, v0⟩ := d64_zero
  have o := (Dw.single f1 f0 v0).1
  rw [v1] at o
  obtain ⟨d, nm⟩ := Dw.div b o m (by norm_num) (by norm_num at hk ⊢; linarith only [hk]) le_rfl (by linarith only [k0]) r1 rM rN
  change Dw _ (nP b l) _ at d
  change |val (nP b l).2| ≤ |val (nP b l).1| / 2 ^ 53 at nm
  have hd := (Dw.head d (by norm_num at hk ⊢; linarith only [hk])).1
  have e := d.err
  rw [show 1 / (L * L) = 1 / L ^ 2 by rw [sq]] at e hd
  have N0 : 0 < 1 / L ^ 2 := by positivity
  rw [abs_of_pos N0] at e hd
  generalize 1 / L ^ 2 = N at *
  have e' : |val (nP b l).1 + val (nP b l).2 - N| ≤ 1 / 2 ^ 70 * N := e.trans (mul_le_mul_of_nonneg_right (by norm_num at hk ⊢; linarith only [hk]) N0.le)
  have l' : |val (nP b l).2| ≤ 9 / 8 / 2 ^ 53 * N := by linarith only [nm, hd, N0]
  refine ⟨d.fh, d.fl, l'.trans (by linarith only [N0]), e', ?_⟩
  have := abs_sub (val (nP b l).1 + val (nP b l).2 - N) (val (nP b l).2)
  rw [show val (nP b l).1 + val (nP b l).2 - N - val (nP b l).2 = val (nP b l).1 - N by ring] at this
  linarith only [this, e', l', N0]

private theorem d64_300 : Fin64 (d64 0x52b0000000000000) ∧ val (d64 0x52b0000000000000) = 2 ^ 300 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x52b0000000000000) (q := 2 ^ 300) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; rfl⟩

/-- `nC` for all `l`. -/
theorem nC_spec (b : Bool) {l : Pair} {k L : ℝ} (hl : Dw k l L) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 20) (L7 : 7 ≤ L) :
    Fin64 (nC b l).1 ∧ Fin64 (nC b l).2 ∧ 0 ≤ val (nC b l).1 ∧ |val (nC b l).2| ≤ 5 / 4 / 2 ^ 53 * (1 / L ^ 2) + 1 / 2 ^ 500 ∧
      |val (nC b l).1 + val (nC b l).2 - 1 / L ^ 2| ≤ 1 / 2 ^ 70 * (1 / L ^ 2) + 1 / 2 ^ 500 ∧ |val (nC b l).1 - 1 / L ^ 2| ≤ 1 / 2 ^ 56 := by
  obtain ⟨f3, v3⟩ := d64_300
  have L0 : 1 ≤ L := by linarith only [L7]
  have h := (Dw.head hl (hk.trans (by norm_num))).2
  rw [abs_of_pos (by linarith only [L0] : 0 < L)] at h
  have h2 := abs_le.1 h.2
  have N0 : 0 < 1 / L ^ 2 := by positivity
  have N1 : 1 / L ^ 2 ≤ 1 / 7 ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) L7 2)
  have p : (0 : ℝ) < 1 / 2 ^ 500 := by positivity
  unfold nC
  split_ifs with c
  · rw [lt_iff hl.fh f3, v3] at c
    have L1 : L ≤ 2 ^ 301 := by norm_num at c h2 ⊢; linarith only [c, h2.1, L0]
    obtain ⟨a1, a2, a3, a4, a5⟩ := nP_spec b hl k0 hk L0 L1
    have a5' := abs_le.1 a5
    generalize 1 / L ^ 2 = N at *
    exact ⟨a1, a2, by linarith only [a5'.1, N0], a3.trans (by linarith only [p]), a4.trans (by linarith only [p]), a5.trans (by linarith only [N1])⟩
  · rw [lt_iff hl.fh f3, v3, not_lt] at c
    have L1 : (2 : ℝ) ^ 299 ≤ L := by norm_num at c h2 ⊢; linarith only [c, h2.2, L0]
    obtain ⟨f0, v0⟩ := d64_zero
    have o := (Dw.single f3 f0 v0).1
    rw [v3] at o
    obtain ⟨a1, a2, a3, a4, a5⟩ := nP_spec b o le_rfl (by norm_num) (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have N2 : 1 / L ^ 2 ≤ 1 / 2 ^ 598 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [show (2 : ℝ) ^ 598 = (2 ^ 299) ^ 2 by rw [← pow_mul]]
      exact pow_le_pow_left₀ (by positivity) L1 2
    have M1 : (1 : ℝ) / (2 ^ 300) ^ 2 ≤ 1 / 2 ^ 598 := by
      rw [← pow_mul]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have M0 : (0 : ℝ) < 1 / (2 ^ 300) ^ 2 := by positivity
    have t : (1 : ℝ) / 2 ^ 598 * 8 ≤ 1 / 2 ^ 500 := by norm_num
    have t' : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 56 := by norm_num
    generalize (1 : ℝ) / 2 ^ 500 = e at *
    generalize (1 : ℝ) / 2 ^ 598 = f at *
    generalize (1 : ℝ) / (2 ^ 300) ^ 2 = M at *
    generalize 1 / L ^ 2 = N at *
    have a4' := abs_le.1 a4
    have a5' := abs_le.1 a5
    refine ⟨a1, a2, by linarith only [a5'.1, M0], a3.trans (by linarith only [N0, M0, M1, t]), abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
    · linarith only [a4'.1, N0, N2, M0, M1, t]
    · linarith only [a4'.2, N0, N2, M0, M1, t]
    · linarith only [a5'.1, N0, N2, M0, M1, t, t']
    · linarith only [a5'.2, N0, N2, M0, M1, t, t']

/-- **The factor in front.** -/
theorem frD_spec (b : Bool) {A X : ℝ} {c : ℕ} {C B n nl : Binary64} {E : Pair} (hc : c < 8) (hA : 8 ≤ A) (fC : Fin64 C) (hC : val C = c) (fB : Fin64 B)
    (B0 : 0 < val B) (cB : c ≤ val B) (Bc : val B < c + 1) (fn : Fin64 n) (fl : Fin64 nl)
    (hl : |val nl| ≤ 5 / 4 / 2 ^ 53 * (1 / (A + (val B - 1) / 2) ^ 2) + 1 / 2 ^ 500)
    (hn : |val n + val nl - 1 / (A + (val B - 1) / 2) ^ 2| ≤ 1 / 2 ^ 70 * (1 / (A + (val B - 1) / 2) ^ 2) + 1 / 2 ^ 500)
    (hE : Da (1 / 2 ^ 58) E X) (h0 : -1900 ≤ X) (h1 : X ≤ 1000) :
    ∃ K : ℤ, ((frD b c C B n nl E).2.2.toNat : ℤ) = K + 2048 ∧ X - 2 ≤ K ∧ K ≤ X + 1 ∧
      1 / 2 ^ 19 ≤ (2 : ℝ) ^ X * ggG c A (val B) / 2 ^ K ∧ (2 : ℝ) ^ X * ggG c A (val B) / 2 ^ K ≤ 2 ^ 5 ∧
      Da ((ggRho c + 40) / 1000 / 2 ^ 53 * ((2 : ℝ) ^ X * ggG c A (val B) / 2 ^ K)) ((frD b c C B n nl E).1, (frD b c C B n nl E).2.1)
        ((2 : ℝ) ^ X * ggG c A (val B) / 2 ^ K) := by
  obtain ⟨K, k1, k2, k3, k4, k5, k6⟩ := xp2_spec b hE h0 h1 (by norm_num)
  obtain ⟨g1, g2, g3⟩ := ggF_spec b hc hA fC hC fB B0 cB Bc fn fl hl hn
  have rho : (ggRho c : ℝ) ≤ 1920 := by
    have : ∀ c < 8, ggRho c ≤ 1920 := by decide
    exact_mod_cast this c hc
  have q0 : (0 : ℝ) < (2 : ℝ) ^ X / 2 ^ K := by positivity
  refine ⟨K, k1, k2, k3, ?_⟩
  have e : (2 : ℝ) ^ X * ggG c A (val B) / 2 ^ K = (2 : ℝ) ^ X / 2 ^ K * ggG c A (val B) := by ring
  rw [e]
  unfold frD
  generalize xp2 b E = D at *
  generalize ggG c A (val B) = G at *
  generalize (2 : ℝ) ^ X / 2 ^ K = Q at *
  have r0 : (0 : ℝ) ≤ ggRho c := Nat.cast_nonneg _
  generalize (ggRho c : ℝ) = ρ at *
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) g2
  have d1 := k6.err
  have d2 := g1.err
  rw [abs_of_pos q0] at d1
  have h3 := (Da.head k6 (by rw [abs_of_pos q0]; exact mul_le_mul_of_nonneg_right (by norm_num) q0.le)).2.2
  rw [abs_of_pos q0] at h3
  have h3' := abs_le.1 h3
  change -(1 / 2 ^ 49 * Q) ≤ val D.1 - Q ∧ val D.1 - Q ≤ 1 / 2 ^ 49 * Q at h3'
  have Q0 : 1 / 4 ≤ Q := by linarith only [h3'.1, h3'.2, k4]
  have Q1 : Q ≤ 4 := by linarith only [h3'.1, k5]
  have lo : 1 / 2 ^ 19 ≤ Q * G := le_trans (by norm_num) (mul_le_mul Q0 g2 (by positivity) q0.le)
  have hi : Q * G ≤ 4 * 4 := mul_le_mul Q1 g3 G0.le (by norm_num)
  refine ⟨lo, hi.trans (by norm_num), ?_⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (2 ^ 100 * (1 / 2 ^ 58) + 128) / 2 ^ 100 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ρ / 1000 / 2 ^ 53 := ⟨_, rfl⟩
  rw [← hκ] at d1
  rw [← hσ] at d2
  have κ1 : κ ≤ 33 / 1000 / 2 ^ 53 := by rw [hκ]; norm_num
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have σ1 : σ ≤ 2 / 2 ^ 53 := by rw [hσ]; linarith only [rho]
  have σ0 : 0 ≤ σ := by rw [hσ]; positivity
  have s1 := Da.self k6
  have s2 := g1.self
  change |val D.1 + val D.2.1 - Q| ≤ _ at d1
  change Dw 0 (D.1, D.2.1) (val D.1 + val D.2.1) at s1
  generalize val D.1 + val D.2.1 = V at *
  generalize val (ggF b c C B n nl).1 + val (ggF b c C B n nl).2 = W at *
  have QG0 := mul_pos q0 G0
  have dd : |V * W - Q * G| ≤ (κ + σ + κ * σ) * (Q * G) := by
    have := T (T (P d1 (le_refl |G|)) (P (le_refl |Q|) d2)) (P d1 d2)
    rw [abs_of_pos G0, abs_of_pos q0] at this
    rw [show V * W - Q * G = (V - Q) * G + Q * (W - G) + (V - Q) * (W - G) by ring]
    linarith only [this]
  have vb : |V| ≤ 2 ^ 5 := by
    have := T d1 (le_refl |Q|); rw [sub_add_cancel, abs_of_pos q0] at this
    have q := mul_le_mul κ1 Q1 q0.le (by norm_num)
    norm_num at q ⊢; linarith only [this, q, Q1]
  have wb : |W| ≤ 2 ^ 5 := by
    have := T d2 (le_refl |G|); rw [sub_add_cancel, abs_of_pos G0] at this
    have q := mul_le_mul σ1 g3 G0.le (by norm_num)
    norm_num at q ⊢; linarith only [this, q, g3]
  have m := pMul_any b s1 s2 (M := 2 ^ 5) (by norm_num) (by norm_num) vb wb
  refine (m.to dd).mono ?_
  have p1 : κ * σ ≤ 1 / 2 ^ 53 * (2 / 2 ^ 53) := mul_le_mul (κ1.trans (by norm_num)) σ1 σ0 (by norm_num)
  have vw : |V * W| ≤ Q * G + (κ + σ + κ * σ) * (Q * G) := by
    have := T dd (le_refl |Q * G|); rw [sub_add_cancel, abs_of_pos QG0] at this; linarith only [this]
  have j := mul_le_mul_of_nonneg_right (show κ + σ + κ * σ ≤ ρ / 1000 / 2 ^ 53 + 34 / 1000 / 2 ^ 53 by
    rw [← hσ]; norm_num at p1 κ1 ⊢; linarith only [p1, κ1]) QG0.le
  have j2 := mul_le_mul_of_nonneg_right rho QG0.le
  have t : (2 : ℝ) ^ 5 / 2 ^ 870 ≤ 1 / 2 ^ 200 := by norm_num
  linarith only [vw, j, j2, t, lo]

end Mathri.Special.BetaincReg.F64
