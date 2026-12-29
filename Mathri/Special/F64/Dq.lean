/-
Pairs of doubles `(h, l)` for positive reals, with FMA (`b`) or without: `Pr k n p X` says that the pair `p` is within
`k·2^-100` relatively of `X`, `2^-n ≤ X ≤ 2^5`, with `|l| ≤ 2^-48·X`. The operations: `pMul` (`Pr.mul`), `pAdn` and `pAd2`
(`Pr.adn`, `Pr.ad2`), which end in a Fast2Sum and give `Prn`, `|l| ≤ 9/8·2^-53·X`; `pHalf`, `pDiv` and `pSqrt` are in
`Mathri.Special.F64.DqDiv`. They are what the
arithmetic-geometric means of the elliptic integrals run in twice the precision.
-/
module

public import Mathri.Special.F64.DqMul
public import Mathri.Special.F64.PairSum
public import Mathri.F64.Dd.F2s
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k j : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

/-- The end of a sum: the exact sum `s + t` of the high parts and the two low parts. -/
private theorem sum_end (hp : Pr k n p X) (hq : Pr k m q Y) (hk : k ≤ 2 ^ 40) (hn : n ≤ 190) (hXY : X + Y ≤ 32)
    {s t : Binary64} (fs : Fin64 s) (ft : Fin64 t) (e : val s + val t = val p.1 + val q.1) (ht : |val t| ≤ 1 / 2 ^ 50 * (X + Y)) :
    Prn (k + 2) n (pF2 s (t + (p.2 + q.2))) (X + Y) := by
  have X0 := hp.pos
  have Y0 := hq.pos
  have hk' : k ≤ 2 ^ 50 := hk.trans (by norm_num)
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 105 * (X + Y) := by
    have : (1 : ℝ) / 2 ^ 190 ≤ X :=
      le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) hp.lo
    linarith only [this, Y0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 105 * (1 / 2 ^ 190))]
  have b1 := abs_le.1 (hp.head hk')
  have b2 := abs_le.1 (hq.head hk')
  have l1 := abs_le.1 hp.ln
  have l2 := abs_le.1 hq.ln
  have e1 := abs_le.1 hp.err
  have e2 := abs_le.1 hq.err
  have T := abs_le.1 ht
  have big : (128 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have hl : |val p.2 + val q.2| ≤ 1 / 2 ^ 48 * (X + Y) := by rw [abs_le]; constructor <;> linarith only [l1.1, l1.2, l2.1, l2.2]
  obtain ⟨f1, -, r1⟩ := op_add hp.fl hq.fl (hl.trans (by linarith only [hXY, X0, Y0, big]))
  have R1 := abs_le.1 r1
  have hc : |val t + val (p.2 + q.2)| ≤ 3 / 2 / 2 ^ 48 * (X + Y) := by
    have h := abs_le.1 hl
    rw [abs_le]; constructor <;> linarith only [R1.1, R1.2, h.1, h.2, hl, T.1, T.2, tiny, X0, Y0]
  obtain ⟨f2, -, r2⟩ := op_add ft f1 (hc.trans (by linarith only [hXY, X0, Y0, big]))
  have R2 := abs_le.1 r2
  have C := abs_le.1 hc
  refine pr_f2 (k := k + 2) fs f2 (hp.lo.trans (by linarith only [Y0])) hXY ?_ ?_ ?_
    (by linarith only [hk, (by norm_num : (2 : ℝ) ^ 40 + 2 ≤ 2 ^ 50)]) (hn.trans (by norm_num))
  · rw [abs_le]; constructor <;> linarith only [e, b1.1, b1.2, b2.1, b2.2, T.1, T.2, X0, Y0]
  · rw [abs_le]; constructor <;> linarith only [R2.1, R2.2, C.1, C.2, hc, tiny, X0, Y0]
  · have kk : (k + 2) / 2 ^ 100 * (X + Y) = k / 2 ^ 100 * X + k / 2 ^ 100 * Y + 2 / 2 ^ 100 * (X + Y) := by ring
    rw [kk, abs_le]
    constructor <;> linarith only [e, e1.1, e1.2, e2.1, e2.2, R1.1, R1.2, R2.1, R2.2, hl, hc, tiny, X0, Y0]

/-- The error of a rounded sum of two high parts. -/
private theorem sum_t (hp : Pr k n p X) (hq : Pr k m q Y) (hk : k ≤ 2 ^ 40) {s t : ℝ}
    (hs : s = Model.roundAt fmt (val p.1 + val q.1)) (e : s + t = val p.1 + val q.1) (hn : n ≤ 190) : |t| ≤ 1 / 2 ^ 50 * (X + Y) := by
  have X0 := hp.pos
  have Y0 := hq.pos
  have hk' : k ≤ 2 ^ 50 := hk.trans (by norm_num)
  obtain ⟨x0, x1, -⟩ := hp.head_bounds hk'
  obtain ⟨y0, y1, -⟩ := hq.head_bounds hk'
  have h := rerr (val p.1 + val q.1)
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 105 * X := by
    have : (1 : ℝ) / 2 ^ 190 ≤ X := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) hp.lo
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 105 * (1 / 2 ^ 190))]
  rw [← hs, abs_of_pos (add_pos x0 y0)] at h
  have h := abs_le.1 h
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2, e, x1, y1, tiny, X0, Y0]

/-- **A sum of positive pairs.** -/
theorem Pr.ad2 (hp : Pr k n p X) (hq : Pr k m q Y) (hk : k ≤ 2 ^ 40) (hn : n ≤ 190) (hXY : X + Y ≤ 32) :
    Prn (k + 2) n (pAd2 p q) (X + Y) := by
  have hk' : k ≤ 2 ^ 50 := hk.trans (by norm_num)
  obtain ⟨x0, x1, -⟩ := hp.head_bounds hk'
  obtain ⟨y0, y1, -⟩ := hq.head_bounds hk'
  have X0 := hp.pos
  have Y0 := hq.pos
  have b9 : (64 : ℝ) ≤ 2 ^ 900 := by norm_num
  obtain ⟨f1, f2, v, e⟩ := t2s_spec hp.fh hq.fh (by rw [abs_of_pos x0]; linarith only [x1, hXY, X0, Y0, b9])
    (by rw [abs_of_pos y0]; linarith only [y1, hXY, X0, Y0, b9])
  exact sum_end hp hq hk hn hXY f1 f2 e (sum_t hp hq hk v e hn)

/-- **A sum with the larger high part first.** -/
theorem Pr.adn (hp : Pr k n p X) (hq : Pr k m q Y) (hk : k ≤ 2 ^ 40) (hn : n ≤ 190) (hXY : X + Y ≤ 32)
    (h : val q.1 ≤ val p.1) : Prn (k + 2) n (pAdn p q) (X + Y) := by
  have hk' : k ≤ 2 ^ 50 := hk.trans (by norm_num)
  obtain ⟨x0, x1, -⟩ := hp.head_bounds hk'
  obtain ⟨y0, y1, -⟩ := hq.head_bounds hk'
  have X0 := hp.pos
  have Y0 := hq.pos
  obtain ⟨f1, f2, v, e, -⟩ := ddl_f2s hp.fh hq.fh (by rw [abs_of_pos x0]; linarith only [x1, hXY, X0, Y0, (by norm_num : (64 : ℝ) ≤ 2 ^ 60)])
    (.inl (by rwa [abs_of_pos x0, abs_of_pos y0]))
  exact sum_end hp hq hk hn hXY f1 f2 e (sum_t hp hq hk v e hn)

end Mathri.Special.F64
