/-
Signed pairs of `Mathri.Special.F64.DqS`: what they satisfy, and differences.
-/
module

public import Mathri.Special.F64.DqDiv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The negative of a pair. -/
def pNeg (p : Pair) : Pair := (-p.1, -p.2)

/-- What a signed pair satisfies. -/
structure Ps (E B : ℝ) (p : Pair) (X : ℝ) : Prop where
  fh : Fin64 p.1
  fl : Fin64 p.2
  hB : |X| ≤ B
  ln : |val p.2| ≤ 5 / 4 / 2 ^ 53 * B
  err : |val p.1 + val p.2 - X| ≤ E

variable {k E B : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

theorem Ps.B0 (h : Ps E B p X) : 0 ≤ B := (abs_nonneg _).trans h.hB

theorem Ps.ln' (h : Ps E B p X) : |val p.2| ≤ 1 / 2 ^ 49 * B := h.ln.trans (by linarith only [h.B0])

/-- The high part. -/
theorem Ps.head (h : Ps E B p X) (hE : E ≤ 1 / 2 ^ 50 * B) : |val p.1| ≤ (1 + 1 / 2 ^ 48) * B := by
  have a := abs_le.1 h.hB
  have b := abs_le.1 h.ln
  have c := abs_le.1 h.err
  rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, hE, h.B0]

/-- **Fast2Sum in any order**, a high part of size `B` and a small low part. -/
theorem ps_f2 {a c : Binary64} (fa : Fin64 a) (fc : Fin64 c) (hB : |X| ≤ B) (B1 : B ≤ 64) (Bl : 1 / 2 ^ 190 ≤ B) (hc : |val c| ≤ 1 / 2 ^ 45 * B)
    (hE : E ≤ 1 / 2 ^ 50 * B) (h : |val a + val c - X| ≤ E) : Ps (E + 1 / 2 ^ 94 * B) B (pF2 a c) X := by
  have B0 : 0 < B := lt_of_lt_of_le (by positivity) Bl
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * B := by
    linarith only [Bl, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * (1 / 2 ^ 190))]
  have h' := abs_le.1 h
  have hB' := abs_le.1 hB
  have hc' := abs_le.1 hc
  have a1 : |val a| ≤ 9 / 8 * B := by rw [abs_le]; constructor <;> linarith only [h'.1, h'.2, hB'.1, hB'.2, hc'.1, hc'.2, hE, B0]
  by_cases hac : |val c| ≤ |val a|
  · obtain ⟨f1, f2, v, e, -⟩ := ddl_f2s fa fc (by linarith only [a1, B1, B0, (by norm_num : (72 : ℝ) ≤ 2 ^ 60)]) (.inl hac)
    refine ⟨f1, f2, hB, ?_, ?_⟩
    · change |val (c - (a + c - a))| ≤ _
      have r := rerr (val a + val c)
      rw [← v] at r
      have w : |val a + val c| ≤ 17 / 16 * B := by rw [abs_le]; constructor <;> linarith only [h'.1, h'.2, hB'.1, hB'.2, hE, B0]
      rw [show val (c - (a + c - a)) = -(val (a + c) - (val a + val c)) by linarith only [e], abs_neg]
      linarith only [r, tiny, w, B0]
    · change |val (a + c) + val (c - (a + c - a)) - X| ≤ _
      rw [e]; linarith only [h, B0]
  · have hac := (not_le.1 hac).le
    have big : (64 : ℝ) ≤ 2 ^ 1000 := by norm_num
    have c0 := abs_nonneg (val c)
    have s0 : |val a + val c| ≤ 2 * |val c| := (abs_add_le _ _).trans (by linarith only [hac])
    obtain ⟨f1, -, e1⟩ := op_add fa fc (by linarith only [s0, hc, B1, B0, big])
    have b1 := abs_le.1 e1
    have b0 := abs_le.1 s0
    have ba := abs_le.1 hac
    have bc := abs_le.1 (le_refl |val c|)
    have s1 : |val (a + c) - val a| ≤ 3 * |val c| + 1 / 2 ^ 1000 := by
      rw [abs_le]; constructor <;> linarith only [b1.1, b1.2, s0, bc.1, bc.2, c0]
    obtain ⟨f2, -, e2⟩ := op_sub f1 fa (by linarith only [s1, hc, B1, B0, big, tiny])
    have b2 := abs_le.1 e2
    have bs := abs_le.1 s1
    have s2 : |val c - val (a + c - a)| ≤ 5 * |val c| + 3 / 2 ^ 1000 := by
      rw [abs_le]; constructor <;> linarith only [b2.1, b2.2, bs.1, bs.2, s1, bc.1, bc.2, c0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]
    obtain ⟨f3, -, e3⟩ := op_sub fc f2 (by linarith only [s2, hc, B1, B0, big, tiny])
    have b3 := abs_le.1 e3
    have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
    refine ⟨f1, f3, hB, ?_, ?_⟩
    · change |val (c - (a + c - a))| ≤ _
      -- exactly: `(a + c) - s` up to the two roundings
      rw [abs_le]
      constructor <;> linarith only [b3.1, b3.2, b2.1, b2.2, b1.1, b1.2, s0, s1, s2, hc, tiny, t0, B0]
    · change |val (a + c) + val (c - (a + c - a)) - X| ≤ _
      rw [abs_le]
      constructor <;> linarith only [b3.1, b3.2, b2.1, b2.2, s1, s2, hc, h'.1, h'.2, tiny, t0, B0]

/-- **A difference** of two terms up to `B`, itself up to `D ≥ B/3`. -/
theorem Ps.subD {D : ℝ} (hD : |X - Y| ≤ D) (hBD : B ≤ 3 * D) (hDB : D ≤ B) (hp : Pr k n p X) (hq : Pr k m q Y) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 40) (hX : X ≤ B) (hY : Y ≤ B) (B1 : B ≤ 32) (Bl : 1 / 2 ^ 180 ≤ B) :
    Ps ((2 * k + 80) / 2 ^ 100 * B) D (pAd2 p (pNeg q)) (X - Y) := by
  have X0 := hp.pos
  have Y0 := hq.pos
  have B0 := X0.trans_le hX
  have hk' : k ≤ 2 ^ 50 := hk.trans (by norm_num)
  obtain ⟨x0, x1, -⟩ := hp.head_bounds hk'
  obtain ⟨y0, y1, -⟩ := hq.head_bounds hk'
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * B := by
    linarith only [Bl, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * (1 / 2 ^ 180))]
  have b9 : (64 : ℝ) ≤ 2 ^ 900 := by norm_num
  have big : (64 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have ny : val (-q.1) = -val q.1 := val_neg hq.fh
  obtain ⟨f1, f2, v, e⟩ := t2s_spec hp.fh (neg_fin hq.fh) (by rw [abs_of_pos x0]; linarith only [x1, hX, B1, b9, X0])
    (by rw [ny, abs_neg, abs_of_pos y0]; linarith only [y1, hY, B1, b9, Y0])
  rw [ny] at v e
  have r := rerr (val p.1 + -val q.1)
  rw [← v] at r
  have dd : |val p.1 + -val q.1| ≤ (1 + 1 / 2 ^ 47) * B := by rw [abs_le]; constructor <;> linarith only [x0, y0, x1, y1, hX, hY, B0]
  have r' := abs_le.1 r
  have ht : |val (t2s p.1 (-q.1)).2| ≤ 9 / 8 / 2 ^ 53 * B := by
    rw [abs_le]; constructor <;> linarith only [r'.1, r'.2, e, dd, tiny, B0]
  have l1 := hp.ln
  have l2 := hq.ln
  have nl : val (-q.2) = -val q.2 := val_neg hq.fl
  have hl : |val p.2 + val (-q.2)| ≤ 1 / 2 ^ 47 * B := by
    rw [nl]
    have a := abs_le.1 l1
    have b := abs_le.1 l2
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, hX, hY]
  obtain ⟨f3, -, e3⟩ := op_add hp.fl (neg_fin hq.fl) (by linarith only [hl, B1, B0, big])
  have a3 := abs_le.1 e3
  have al := abs_le.1 hl
  have at' := abs_le.1 ht
  have hc : |val (t2s p.1 (-q.1)).2 + val (p.2 + -q.2)| ≤ 5 / 4 / 2 ^ 47 * B := by
    rw [abs_le]; constructor <;> linarith only [a3.1, a3.2, al.1, al.2, hl, at'.1, at'.2, tiny, B0]
  obtain ⟨f4, -, e4⟩ := op_add f2 f3 (by linarith only [hc, B1, B0, big])
  have a4 := abs_le.1 e4
  have ac := abs_le.1 hc
  have ex := abs_le.1 hp.err
  have ey := abs_le.1 hq.err
  have kX : k / 2 ^ 100 * X ≤ k / 2 ^ 100 * B := mul_le_mul_of_nonneg_left hX (by positivity)
  have kY : k / 2 ^ 100 * Y ≤ k / 2 ^ 100 * B := mul_le_mul_of_nonneg_left hY (by positivity)
  have E0 : (2 * k + 8) / 2 ^ 100 * B ≤ 1 / 2 ^ 55 * B := mul_le_mul_of_nonneg_right (by
    rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]) B0.le
  have := ps_f2 (X := X - Y) (B := D) (E := (2 * k + 8) / 2 ^ 100 * B) f1 f4 hD
    (by linarith only [B1, hDB, B0]) (by linarith only [Bl, hBD, (by norm_num : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 180 / 8)]) (by rw [abs_le]; constructor <;> linarith only [a4.1, a4.2, ac.1, ac.2, hc, tiny, B0, hBD]) (E0.trans (by linarith only [hBD, B0]))
    (by
      rw [show (2 * k + 8) / 2 ^ 100 * B = k / 2 ^ 100 * B + k / 2 ^ 100 * B + 8 / 2 ^ 100 * B by ring, abs_le]
      constructor <;> linarith only [a4.1, a4.2, a3.1, a3.2, hc, hl, nl, e, ex.1, ex.2, ey.1, ey.2, kX, kY, tiny, B0])
  refine ⟨this.fh, this.fl, this.hB, this.ln, this.err.trans (by linarith only [B0, hDB])⟩

theorem Ps.sub (hp : Pr k n p X) (hq : Pr k m q Y) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 40) (hX : X ≤ B) (hY : Y ≤ B) (B1 : B ≤ 32) (Bl : 1 / 2 ^ 180 ≤ B) :
    Ps ((2 * k + 80) / 2 ^ 100 * B) B (pAd2 p (pNeg q)) (X - Y) :=
  Ps.subD (by have := hp.pos; have := hq.pos; rw [abs_le]; constructor <;> linarith) (by linarith only [Bl, (by positivity : (0 : ℝ) < 1 / 2 ^ 180)]) le_rfl
    hp hq k0 hk hX hY B1 Bl

end Mathri.Special.F64
