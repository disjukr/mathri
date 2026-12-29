/-
`p = √(2(ex + 1))` as an argument of the rows of the binary64 `lambertw0` and `lambertwm1`, with FMA (`b`) or without:

* `pq`: `p` as `ph + r/(2p)` (`pq_spec`).
-/
module

public import Mathri.Special.Lambertw0.F64.Cell
public import Mathri.Special.F64.PairSum
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Sqrt
import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof

@[expose] public section

namespace Mathri.Special.Lambertw0.F64

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Erf Mathri.Atan Mathri.Special.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `RN(1/e)`, up, and the rest; `RN(2e)` and the rest. -/
def wEh : ℕ := 0x3fd78b56362cef38
def wEl : ℕ := 0xbc6ca8a4270fadf5
def wF : ℕ := 0x4015bf0a8b145769
def wFl : ℕ := 0x3cb4d57ee2b1013a

/-- `q - ph²`. -/
def resE (b : Bool) (ph q : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma (-ph) ph q else q - ph * ph - mulE false ph ph (ph * ph)

/-- `(ph, r)`: `p² ≈ ph² + r`. -/
def pq (b : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let s := t2s (x + d64 wEh) (d64 wEl)
  let q := s.1 * d64 wF
  let ph := ExecFloat.Binary.sqrt q
  (ph, resE b ph q + (s.1 * d64 wFl + s.2 * d64 wF + mulE b s.1 (d64 wF) q))

/-- `p`. -/
noncomputable def pR (x : ℝ) : ℝ := Real.sqrt (2 * (Real.exp 1 * x + 1))

theorem e_near : |Real.exp 1 - (6121026514868073 / 2251799813685248 + 2932120240029853 / 20282409603651670423947251286016)| ≤
    1 / 2 ^ 106 := by
  have h := FloatLib.Numerics.Enclosure.BinaryGrid.contains_exp 1 40 160
  obtain ⟨h1, h2⟩ := h
  have a : (6121026514868073 / 2251799813685248 + 2932120240029853 / 20282409603651670423947251286016 - 1 / 2 ^ 106 : ℚ) ≤
      (FloatLib.Numerics.Enclosure.BinaryGrid.exp 1 40 160).lo := by decide +kernel
  have b : (FloatLib.Numerics.Enclosure.BinaryGrid.exp 1 40 160).hi ≤
      (6121026514868073 / 2251799813685248 + 2932120240029853 / 20282409603651670423947251286016 + 1 / 2 ^ 106 : ℚ) := by
    decide +kernel
  have a' := (Rat.cast_le (K := ℝ)).2 a
  have b' := (Rat.cast_le (K := ℝ)).2 b
  push_cast at a' b' h1 h2
  rw [abs_le]
  constructor <;> linarith only [a', b', h1, h2]

private theorem words_spec :
    (Fin64 (d64 wEh) ∧ val (d64 wEh) = 828390857088487 / 2251799813685248) ∧
    (Fin64 (d64 wEl) ∧ val (d64 wEl) = -(8066722331340277 / 649037107316853453566312041152512)) ∧
    (Fin64 (d64 wF) ∧ val (d64 wF) = 6121026514868073 / 1125899906842624) ∧
    (Fin64 (d64 wFl) ∧ val (d64 wFl) = 2932120240029853 / 10141204801825835211973625643008) := by
  have a := of_decodes (w := wEh) (q := 828390857088487 / 2251799813685248) (by decide +kernel)
  have b := of_decodes (w := wEl) (q := -(8066722331340277 / 649037107316853453566312041152512)) (by decide +kernel)
  have c := of_decodes (w := wF) (q := 6121026514868073 / 1125899906842624) (by decide +kernel)
  have d := of_decodes (w := wFl) (q := 2932120240029853 / 10141204801825835211973625643008) (by decide +kernel)
  push_cast at a b c d
  exact ⟨a, b, c, d⟩

/-- `x + 1/e` as a pair. -/
private theorem dsum {x : Binary64} (fx : Fin64 x) (h0 : -(Real.exp 1)⁻¹ ≤ val x) (h1 : val x ≤ -(3 / 20)) :
    Fin64 (t2s (x + d64 wEh) (d64 wEl)).1 ∧ Fin64 (t2s (x + d64 wEh) (d64 wEl)).2 ∧
      1 / 2 ^ 56 ≤ val (t2s (x + d64 wEh) (d64 wEl)).1 + val (t2s (x + d64 wEh) (d64 wEl)).2 ∧
      |val (t2s (x + d64 wEh) (d64 wEl)).1 + val (t2s (x + d64 wEh) (d64 wEl)).2 - (val x + (Real.exp 1)⁻¹)| ≤ 1 / 2 ^ 107 ∧
      |val (t2s (x + d64 wEh) (d64 wEl)).2| ≤
        (val (t2s (x + d64 wEh) (d64 wEl)).1 + val (t2s (x + d64 wEh) (d64 wEl)).2) / 2 ^ 53 + 1 / 2 ^ 200 := by
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, -⟩ := words_spec
  have he := abs_le.1 e_near
  have e0 := Real.exp_pos 1
  have ei : |(Real.exp 1)⁻¹ - (828390857088487 / 2251799813685248 - 8066722331340277 / 649037107316853453566312041152512)| ≤
      1 / 2 ^ 107 := by
    rw [show (Real.exp 1)⁻¹ - (828390857088487 / 2251799813685248 - 8066722331340277 / 649037107316853453566312041152512) =
      (1 - Real.exp 1 * (828390857088487 / 2251799813685248 - 8066722331340277 / 649037107316853453566312041152512)) *
        (Real.exp 1)⁻¹ by field_simp, abs_mul, abs_of_pos (inv_pos.2 e0), ← div_eq_mul_inv, div_le_iff₀ e0]
    have e2 : 27 / 10 ≤ Real.exp 1 := by linarith only [he.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e2 (by positivity))
    rw [abs_le]
    constructor <;> linarith only [he.1, he.2]
  have ei' := abs_le.1 ei
  -- the first sum is exact
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) (-3) (by
    rw [abs_of_neg (by linarith only [h1])]; norm_num; linarith only [h1])
  have ek : val x + val (d64 wEh) = ((n + 13254253713415792 : ℤ) : ℝ) * 2 ^ (-55 : ℤ) := by
    rw [hn, v1]; push_cast; norm_num; ring
  have lo : (0 : ℝ) < ((n + 13254253713415792 : ℤ) : ℝ) := by
    have : 0 < val x + val (d64 wEh) := by rw [v1]; linarith only [h0, ei'.2]
    rw [ek] at this
    exact pos_of_mul_pos_left this (by positivity)
  have lo' : 1 ≤ n + 13254253713415792 := by exact_mod_cast lo
  have hi : n + 13254253713415792 < 2 ^ 53 := by
    have : val x + val (d64 wEh) < 1 / 4 := by rw [v1]; linarith only [h1]
    rw [ek] at this
    have h : ((n + 13254253713415792 : ℤ) : ℝ) < 2 ^ 53 := by norm_num at this ⊢; linarith only [this]
    exact_mod_cast h
  obtain ⟨fd, vd⟩ := add_ex fx f1 (by rw [ek]; exact onGrid_of_int _ _ (by rw [abs_of_pos (by omega)]; exact hi) (by norm_num))
    (by rw [v1, abs_le]; constructor <;> linarith only [h0, h1, ei'.2])
  have dpos : 1 / 2 ^ 55 ≤ val (x + d64 wEh) := by
    rw [vd, ek]
    have : (1 : ℝ) ≤ ((n + 13254253713415792 : ℤ) : ℝ) := by exact_mod_cast lo'
    norm_num at this ⊢; linarith only [this]
  have dhi : val (x + d64 wEh) ≤ 1 / 4 := by rw [vd, v1]; linarith only [h1]
  obtain ⟨g1, g2, w1, w2⟩ := t2s_spec fd f2 (by
    rw [abs_of_pos (by linarith only [dpos])]; exact dhi.trans (by norm_num)) (by rw [v2, abs_neg]; norm_num)
  have hs : 1 / 2 ^ 56 ≤ val (x + d64 wEh) + val (d64 wEl) := by rw [v2]; linarith only [dpos]
  refine ⟨g1, g2, by rw [w2]; exact hs, ?_, ?_⟩
  · rw [w2, vd, v1, v2, abs_sub_comm]
    refine le_trans (le_of_eq ?_) ei
    congr 1; ring
  · rw [w2]
    have := rn_err (val (x + d64 wEh) + val (d64 wEl))
    rw [← w1, abs_of_pos (by linarith only [hs] : 0 < val (x + d64 wEh) + val (d64 wEl))] at this
    rwa [show val (t2s (x + d64 wEh) (d64 wEl)).2 =
      -(val (t2s (x + d64 wEh) (d64 wEl)).1 - (val (x + d64 wEh) + val (d64 wEl))) by linarith only [w2], abs_neg]

/-- `q - ph²` for `ph = RN(√q)`. -/
private theorem resE_spec (b : Bool) {q : Binary64} (fq : Fin64 q) (h0 : 1 / 2 ^ 56 ≤ val q) (h1 : val q ≤ 2) :
    Fin64 (ExecFloat.Binary.sqrt q) ∧ 1 / 2 ^ 30 ≤ val (ExecFloat.Binary.sqrt q) ∧
      |val q - val (ExecFloat.Binary.sqrt q) ^ 2| ≤ 201 / 100 / 2 ^ 53 * val q ∧
      Fin64 (resE b (ExecFloat.Binary.sqrt q) q) ∧
      |val (resE b (ExecFloat.Binary.sqrt q) q) - (val q - val (ExecFloat.Binary.sqrt q) ^ 2)| ≤ val q / 2 ^ 102 + 1 / 2 ^ 190 := by
  have q0 : 0 ≤ val q := le_trans (by positivity) h0
  have fs := sqrt_fin fq q0
  have es := rn_err (Real.sqrt (val q))
  rw [← sqrt_val fq q0, abs_of_nonneg (Real.sqrt_nonneg _)] at es
  have sq := Real.sq_sqrt q0
  have s1 : 1 / 2 ^ 28 ≤ Real.sqrt (val q) := Real.le_sqrt_of_sq_le (by refine le_trans (le_of_eq (by norm_num)) h0)
  have s2 : Real.sqrt (val q) ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [h1]⟩
  set s := Real.sqrt (val q)
  set ph := ExecFloat.Binary.sqrt q
  have es' : |val ph - s| ≤ s * (1001 / 1000 / 2 ^ 53) := by linarith only [es, s1]
  obtain ⟨u1, u2⟩ := abs_le.1 es'
  have p1 : 1 / 2 ^ 30 ≤ val ph := by linarith only [u1, s1]
  have p2 : val ph ≤ 8 / 5 := by linarith only [u2, s2]
  have e1 : |val q - val ph ^ 2| ≤ 201 / 100 / 2 ^ 53 * val q := by
    rw [← sq, show s ^ 2 - val ph ^ 2 = -((val ph - s) * (val ph + s)) by ring, abs_neg, abs_mul,
      abs_of_pos (by linarith only [p1, s1] : 0 < val ph + s)]
    have a : val ph + s ≤ s * (2 + 1 / 2 ^ 50) := by linarith only [u2, s1]
    refine (mul_le_mul es' a (by linarith only [p1, s1]) (by linarith only [(abs_nonneg _).trans es'])).trans ?_
    have : 0 ≤ s ^ 2 := sq_nonneg s
    linarith only [this]
  refine ⟨fs, p1, e1, ?_⟩
  have pp : val ph * val ph ≤ 3 := by nlinarith only [p1, p2]
  have pp0 : 0 ≤ val ph * val ph := mul_self_nonneg _
  have e1' := abs_le.1 e1
  cases b
  · simp only [resE, Bool.false_eq_true, ite_false]
    obtain ⟨f1, f2, k1, k2⟩ := mulE_spec false fs fs (by rw [abs_of_pos (by linarith only [p1])]; refine le_trans (by norm_num) p1)
      (by rw [abs_of_pos (by linarith only [p1])]; linarith only [p2]) (by
        rw [abs_of_pos (by linarith only [p1])]; refine le_trans (by norm_num) p1)
      (by rw [abs_of_pos (by linarith only [p1])]; linarith only [p2]) (by rw [abs_of_nonneg pp0]; linarith only [pp])
    rw [abs_of_nonneg pp0] at k1 k2
    have k1' := abs_le.1 k1
    have m1 : |val q - val (ph * ph)| ≤ 302 / 100 / 2 ^ 53 * val q + 1 / 2 ^ 199 := by
      rw [abs_le]; constructor <;> nlinarith only [k1'.1, k1'.2, e1'.1, e1'.2, q0]
    obtain ⟨f3, v3⟩ := sub_ok fq f1 (m1.trans (by linarith only [h1]))
    have k3 := rn_err (val q - val (ph * ph))
    rw [← v3] at k3
    have m2 : |val (mulE false ph ph (ph * ph))| ≤ 102 / 100 / 2 ^ 53 * val q + 1 / 2 ^ 198 := by
      have := abs_le.1 k2
      rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, k1'.1, k1'.2, e1'.1, e1'.2, q0]
    have m3 := abs_sub (val (q - ph * ph)) (val (mulE false ph ph (ph * ph)))
    have m4 := abs_le_of_sub k3
    obtain ⟨f4, v4⟩ := sub_ok f3 f2 (m3.trans (by linarith only [m1, m2, m4, h1]))
    have k4 := rn_err (val (q - ph * ph) - val (mulE false ph ph (ph * ph)))
    rw [← v4] at k4
    refine ⟨f4, ?_⟩
    have a := abs_le.1 k2
    have b := abs_le.1 k3
    have c := abs_le.1 k4
    rw [abs_le]
    constructor <;> nlinarith only [a.1, a.2, b.1, b.2, c.1, c.2, m1, m2, m3, m4, e1'.1, e1'.2, q0]
  · simp only [resE, ite_true]
    have e : val (-ph) * val ph + val q = val q - val ph ^ 2 := by rw [val_neg fs]; ring
    have f := fma_fin (neg_fin fs) fs fq (big64 (by rw [e]; linarith only [e1, h1]))
    have k := rn_err (val (-ph) * val ph + val q)
    rw [← fma_val f, e] at k
    exact ⟨f, by linarith only [k, e1, q0]⟩

/-- **`p`.** -/
theorem pq_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (h0 : -(Real.exp 1)⁻¹ ≤ val x) (h1 : val x ≤ -(3 / 20)) :
    Fin64 (pq b x).1 ∧ Fin64 (pq b x).2 ∧ 1 / 2 ^ 30 ≤ val (pq b x).1 ∧ val (pq b x).1 ≤ 3 / 2 ∧ 1 / 2 ^ 28 ≤ pR (val x) ∧
      |val (pq b x).1 ^ 2 + val (pq b x).2 - pR (val x) ^ 2| ≤ pR (val x) ^ 2 / 2 ^ 95 + 1 / 2 ^ 100 ∧
      |val (pq b x).2| ≤ 49 / 10 / 2 ^ 53 * pR (val x) ^ 2 + 1 / 2 ^ 100 := by
  obtain ⟨g1, g2, s0, s1, s2⟩ := dsum fx h0 h1
  obtain ⟨-, -, ⟨fF, vF⟩, ⟨fL, vL⟩⟩ := words_spec
  have he := abs_le.1 e_near
  have e0 := Real.exp_pos 1
  set t1 := (t2s (x + d64 wEh) (d64 wEl)).1
  set t2 := (t2s (x + d64 wEh) (d64 wEl)).2
  have s1' := abs_le.1 s1
  have s2' := abs_le.1 s2
  set D := val x + (Real.exp 1)⁻¹ with hD
  have D0 : 1 / 2 ^ 57 ≤ D := by linarith only [s0, s1'.2]
  have D1 : D ≤ 11 / 50 := by
    have : (Real.exp 1)⁻¹ ≤ 37 / 100 := by rw [inv_le_comm₀ e0 (by norm_num)]; linarith only [he.1]
    linarith only [this, h1, hD]
  have hP : pR (val x) ^ 2 = 2 * Real.exp 1 * D := by
    have : 2 * (Real.exp 1 * val x + 1) = 2 * Real.exp 1 * D := by rw [hD]; field_simp
    unfold pR; rw [this, Real.sq_sqrt (mul_nonneg (by linarith only [e0]) (by linarith only [D0]))]
  have P0 : 5 * D ≤ pR (val x) ^ 2 := by rw [hP]; nlinarith only [he.1, D0]
  have P1 : pR (val x) ^ 2 ≤ 6 * D := by rw [hP]; nlinarith only [he.2, D0]
  have pR0 : 1 / 2 ^ 28 ≤ pR (val x) := by
    have n : 0 ≤ pR (val x) := Real.sqrt_nonneg _
    by_contra hc
    rw [not_le] at hc
    have := mul_self_lt_mul_self n hc
    norm_num at this D0; linarith only [this, D0, P0]
  have T0 : 1 / 2 ^ 58 ≤ val t1 := by linarith only [s0, s2'.2]
  have T1 : val t1 ≤ 1 / 4 := by linarith only [s1'.2, s2'.1, D1, D0]
  have T1D : |val t1 - D| ≤ D / 2 ^ 48 := by
    rw [abs_le]; constructor <;> linarith only [s1'.1, s1'.2, s2'.1, s2'.2, D0]
  have T1D' := abs_le.1 T1D
  have t0 : 0 < val t1 := by linarith only [T0]
  -- the product
  have pb : |val t1 * val (d64 wF)| ≤ 2 := by
    rw [vF, abs_of_pos (by positivity)]; linarith only [T1]
  obtain ⟨f1, f2, k1, k2⟩ := mulE_spec b g1 fF (by rw [abs_of_pos t0]; exact le_trans (by norm_num) T0)
    (by rw [abs_of_pos t0]; linarith only [T1]) (by rw [vF, abs_of_pos (by positivity)]; norm_num)
    (by rw [vF, abs_of_pos (by positivity)]; norm_num) (pb.trans (by norm_num))
  have hpos : 0 < val t1 * (6121026514868073 / 1125899906842624) := by positivity
  rw [vF, abs_of_pos hpos] at k1 k2
  have k1' := abs_le.1 k1
  have k2' := abs_le.1 k2
  -- its rest
  obtain ⟨f3, v3⟩ := mul_ok g1 fL (by rw [vL, abs_of_pos (by positivity)]; linarith only [T1])
  have k3 := rn_err (val t1 * val (d64 wFl))
  have hpos3 : 0 < val t1 * (2932120240029853 / 10141204801825835211973625643008) := by positivity
  rw [← v3, vL, abs_of_pos hpos3] at k3
  have k3' := abs_le.1 k3
  have a2 : |val t2 * (6121026514868073 / 1125899906842624)| ≤ 6121026514868073 / 1125899906842624 * (D / 2 ^ 53 * (1 + 1 / 2 ^ 40)) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6121026514868073 / 1125899906842624), mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [s2, s1'.2, D0]) (by positivity)
  obtain ⟨f4, v4⟩ := mul_ok g2 fF (by rw [vF]; linarith only [a2, D1])
  have k4 := rn_err (val t2 * val (d64 wF))
  rw [← v4, vF] at k4
  have a2' := abs_le.1 a2
  have k4' := abs_le.1 k4
  have a5 : |val (t1 * d64 wFl) + val (t2 * d64 wF)| ≤ 81 / 10 * (D / 2 ^ 53) := by
    rw [abs_le]
    constructor <;> linarith only [k3'.1, k3'.2, k4'.1, k4'.2, a2'.1, a2'.2, a2, T1D'.1, T1D'.2, D0]
  obtain ⟨f5, v5⟩ := add_ok f3 f4 (a5.trans (by linarith only [D1]))
  have k5 := rn_err (val (t1 * d64 wFl) + val (t2 * d64 wF))
  rw [← v5] at k5
  have k5' := abs_le.1 k5
  have a5' := abs_le.1 a5
  have a6 : |val (t1 * d64 wFl + t2 * d64 wF) + val (mulE b t1 (d64 wF) (t1 * d64 wF))| ≤ 136 / 10 * (D / 2 ^ 53) + 1 / 2 ^ 190 := by
    rw [abs_le]
    constructor <;> linarith only [k5'.1, k5'.2, k2'.1, k2'.2, k1'.1, k1'.2, a5'.1, a5'.2, a5, T1D'.1, T1D'.2, D0]
  obtain ⟨f6, v6⟩ := add_ok f5 f2 (a6.trans (by linarith only [D1]))
  have k6 := rn_err (val (t1 * d64 wFl + t2 * d64 wF) + val (mulE b t1 (d64 wF) (t1 * d64 wF)))
  rw [← v6] at k6
  have k6' := abs_le.1 k6
  have a6' := abs_le.1 a6
  -- the square root
  have Q0 : 5 * D ≤ val (t1 * d64 wF) := by linarith only [k1'.1, T1D'.1, D0]
  have Q1 : val (t1 * d64 wF) ≤ 11 / 2 * D := by linarith only [k1'.2, T1D'.2, D0]
  obtain ⟨r1, r2, r3, r4, r5⟩ := resE_spec b f1 (by linarith only [Q0, D0]) (by linarith only [Q1, D1])
  have r3' := abs_le.1 r3
  have r5' := abs_le.1 r5
  have hz1 : (pq b x).1 = ExecFloat.Binary.sqrt (t1 * d64 wF) := rfl
  have hz2 : (pq b x).2 = resE b (ExecFloat.Binary.sqrt (t1 * d64 wF)) (t1 * d64 wF) +
    (t1 * d64 wFl + t2 * d64 wF + mulE b t1 (d64 wF) (t1 * d64 wF)) := rfl
  rw [hz1, hz2]
  set q := t1 * d64 wF
  set ph := ExecFloat.Binary.sqrt q
  set ql := t1 * d64 wFl + t2 * d64 wF + mulE b t1 (d64 wF) q
  -- `q + ql` against `p²`
  have hq : |val q + val ql - pR (val x) ^ 2| ≤ D / 2 ^ 97 + 1 / 2 ^ 102 := by
    have i1 : |val q + val ql - (val t1 * (6121026514868073 / 1125899906842624) + val t1 * (2932120240029853 / 10141204801825835211973625643008) +
        val t2 * (6121026514868073 / 1125899906842624))| ≤ D / 2 ^ 99 + 1 / 2 ^ 185 := by
      rw [abs_le]
      constructor <;> linarith only [k1'.1, k1'.2, k2'.1, k2'.2, k3'.1, k3'.2, k4'.1, k4'.2, k5'.1, k5'.2, k6'.1, k6'.2, a2, a5, a6,
        T1D'.1, T1D'.2, D0]
    have i2 : |(val t1 + val t2) * (2 * Real.exp 1) - pR (val x) ^ 2| ≤ 6 / 2 ^ 107 := by
      rw [hP, show (val t1 + val t2) * (2 * Real.exp 1) - 2 * Real.exp 1 * D = (val t1 + val t2 - D) * (2 * Real.exp 1) by ring,
        abs_mul, abs_of_pos (by linarith only [e0] : 0 < 2 * Real.exp 1)]
      refine (mul_le_mul s1 (show 2 * Real.exp 1 ≤ 6 by linarith only [he.2]) (by linarith only [e0]) (by positivity)).trans ?_
      norm_num
    have i3 : |(val t1 + val t2) * (2 * Real.exp 1 - (6121026514868073 / 1125899906842624 +
        2932120240029853 / 10141204801825835211973625643008))| ≤ 1 / 2 ^ 105 := by
      rw [abs_mul]
      have a : |val t1 + val t2| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith only [s1'.1, s1'.2, D0, D1]
      have b : |2 * Real.exp 1 - (6121026514868073 / 1125899906842624 + 2932120240029853 / 10141204801825835211973625643008)| ≤
          2 / 2 ^ 106 := by
        rw [abs_le]; constructor <;> linarith only [he.1, he.2]
      refine (mul_le_mul a b (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have i4 : |val t2 * (2932120240029853 / 10141204801825835211973625643008)| ≤ D / 2 ^ 103 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2932120240029853 / 10141204801825835211973625643008)]
      refine (mul_le_mul_of_nonneg_right (show |val t2| ≤ D / 2 ^ 52 by linarith only [s2, s1'.2, D0]) (by positivity)).trans ?_
      linarith only [D0]
    have i1' := abs_le.1 i1
    have i2' := abs_le.1 i2
    have i3' := abs_le.1 i3
    have i4' := abs_le.1 i4
    rw [abs_le]
    constructor <;> linarith only [i1'.1, i1'.2, i2'.1, i2'.2, i3'.1, i3'.2, i4'.1, i4'.2, D0]
  have hq' := abs_le.1 hq
  -- the rest
  have cE : 6121026514868073 / 1125899906842624 * (D / 2 ^ 53) ≤ pR (val x) ^ 2 / 2 ^ 53 * (1 + 1 / 2 ^ 40) := by
    rw [hP]; nlinarith only [he.1, D0]
  have a7 : |val ql| ≤ 5 / 2 / 2 ^ 53 * pR (val x) ^ 2 + 1 / 2 ^ 180 := by
    rw [abs_le]
    constructor <;> linarith only [k1'.1, k1'.2, k2'.1, k2'.2, k3'.1, k3'.2, k4'.1, k4'.2, k5'.1, k5'.2, k6'.1, k6'.2, a2, a2'.1, a2'.2,
      a5, a6, T1D'.1, T1D'.2, D0, cE]
  have a7' := abs_le.1 a7
  have a8 : |val (resE b ph q) + val ql| ≤ 47 / 10 / 2 ^ 53 * pR (val x) ^ 2 + 1 / 2 ^ 150 := by
    rw [abs_le]
    constructor <;> linarith only [r3'.1, r3'.2, r5'.1, r5'.2, a7'.1, a7'.2, hq'.1, hq'.2, P0, P1, D0, a7]
  obtain ⟨f7, v7⟩ := add_ok r4 f6 (a8.trans (by linarith only [P1, D1]))
  have k7 := rn_err (val (resE b ph q) + val ql)
  rw [← v7] at k7
  have k7' := abs_le.1 k7
  have a8' := abs_le.1 a8
  refine ⟨r1, f7, r2, ?_, pR0, ?_, ?_⟩
  · by_contra hc
    rw [not_le] at hc
    nlinarith only [hc, r3'.1, Q1, D1]
  · rw [abs_le]
    constructor <;> linarith only [k7'.1, k7'.2, r5'.1, r5'.2, hq'.1, hq'.2, a8, P0, P1, Q1, D0]
  · rw [abs_le]
    constructor <;> linarith only [k7'.1, k7'.2, a8'.1, a8'.2, a8, P1, D1]

end Mathri.Special.Lambertw0.F64
