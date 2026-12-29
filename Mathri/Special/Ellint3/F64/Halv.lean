/-
A halving of Carlson's form of the third kind in pairs (`Mathri.Special.Real.EllPArg`), on the pairs of any size of
`Mathri.Special.F64.Wp`: `x = z - σ`, `y = z - mσ`, `z` and `p = z - Nσ` are positive and only added, multiplied and rooted, so
their relative errors hardly grow.

- `hRt`: `λ = √x√y + √x√z + √y√z` and `1/d`, `d = (√p + √x)(√p + √y)(√p + √z)` (`hRt_ok`).
- `hMv`: the next `x, y, z, p` (`hMv_ok`).
-/
module

public import Mathri.Special.F64.WpMul
public import Mathri.Special.F64.WpDiv
public import Mathri.Special.Real.EllPArg
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `1`. -/
def pOne : Pair := (d64 0x3ff0000000000000, d64 0)

/-- `λ` and `1/d`. -/
def hRt (b : Bool) (x y z p : Pair) : Pair × Pair :=
  let a := pSqrt b x
  let c := pSqrt b y
  let e := pSqrt b z
  let d := pSqrt b p
  (rAdd (rMul b e (rAdd c a)) (rMul b a c), pNrm (pDiv b pOne (rMul b (rMul b (rAdd d a) (rAdd d c)) (rAdd d e))))

theorem zero_ok : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); push_cast at this; exact this

theorem pOne_wp : Wp 0 0 0 pOne 1 := by
  obtain ⟨f, v⟩ := dq_one_ok
  obtain ⟨g, w⟩ := zero_ok
  exact ⟨f, g, .inr (by norm_num), by norm_num, by change |val (d64 0)| ≤ _; rw [w]; simp, by
    change |val (d64 0x3ff0000000000000) + val (d64 0) - 1| ≤ _; rw [v, w]; simp⟩

/-- The root of a number between `2^-130` and `2^130`. -/
private theorem root {k l : ℝ} {p : Pair} {X : ℝ} (b : Bool) (h : Wp k l 130 p X) (X0 : 0 < X) (hk : k ≤ 2 ^ 43) (hl : l ≤ 2 ^ 8) :
    Wp (k / 2 + 2 ^ 15) (l / 2 + 2) 65 (pSqrt b p) √X := by
  have h1 := h.lo.resolve_left X0.ne'
  have h2 := h.hi
  rw [abs_of_pos X0] at h1 h2
  have R0 := Real.sqrt_pos.2 X0
  refine (h.sqrt b X0 (hk.trans (by norm_num)) (hl.trans (by norm_num)) (by norm_num)).size (.inr ?_) ?_
  · rw [abs_of_pos R0]; exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) h1)
  · rw [abs_of_pos R0]; exact Real.sqrt_le_iff.2 ⟨by norm_num, h2.trans (by norm_num)⟩

variable {k l : ℝ} {x y z p : Pair} {X Y Z P : ℝ}

/-- **The roots of a halving.** -/
theorem hRt_ok (b : Bool) (hx : Wp k l 130 x X) (hy : Wp k l 130 y Y) (hz : Wp k l 130 z Z) (hp : Wp k l 130 p P)
    (X0 : 0 < X) (Y0 : 0 < Y) (Z0 : 0 < Z) (P0 : 0 < P) (hk : k ≤ 2 ^ 43) (l0 : 0 ≤ l) (hl : l ≤ 2 ^ 8) :
    Wp (k + 2 ^ 18) (l + 10) 140 (hRt b x y z p).1 (√Z * (√Y + √X) + √X * √Y) ∧
      Wp (3 / 2 * k + 2 ^ 19) (9 / 8) 198 (hRt b x y z p).2 (1 / ((√P + √X) * (√P + √Y) * (√P + √Z))) := by
  have rx := root b hx X0 hk hl
  have ry := root b hy Y0 hk hl
  have rz := root b hz Z0 hk hl
  have rp := root b hp P0 hk hl
  have x0 := Real.sqrt_pos.2 X0
  have y0 := Real.sqrt_pos.2 Y0
  have z0 := Real.sqrt_pos.2 Z0
  have p0 := Real.sqrt_pos.2 P0
  norm_num at hk hl
  have K1 : k / 2 + 2 ^ 15 ≤ 2 ^ 47 := by norm_num; linarith only [hk]
  have L1 : l / 2 + 2 ≤ 2 ^ 10 := by norm_num; linarith only [hl]
  have L0 : 0 ≤ l / 2 + 2 := by linarith only [l0]
  have add : ∀ {p q : Pair} {A B : ℝ}, Wp (k / 2 + 2 ^ 15) (l / 2 + 2) 65 p A → Wp (k / 2 + 2 ^ 15) (l / 2 + 2) 65 q B → 0 < A → 0 < B →
      Wp (k / 2 + 2 ^ 15 + 2 ^ 7) (l / 2 + 4) 66 (rAdd p q) (A + B) := fun {p q A B} h1 h2 a0 b0 =>
    (h1.radd h2 (mul_pos a0 b0).le K1 L1 L0 (by norm_num)).mono le_rfl (by linarith only) le_rfl
  have nz : ∀ {A B : ℝ}, 0 < A → 0 < B → (A = 0 ∨ B = 0 → |A| ≤ 2 ^ 60 ∧ |B| ≤ 2 ^ 60) := fun a0 b0 h =>
    (h.elim a0.ne' b0.ne').elim
  constructor
  · have m1 := rz.rmul b (add ry rx y0 x0) K1 (by norm_num; linarith only [hk]) L1 (by norm_num; linarith only [hl]) (by norm_num) (by norm_num)
      (by norm_num) (nz z0 (add_pos y0 x0))
    have m2 := rx.rmul b ry K1 K1 L1 L1 (by norm_num) (by norm_num) (by norm_num) (nz x0 y0)
    exact ((m1.mono (k' := k + 2 ^ 17) (l' := l + 8) (n' := 139) (by norm_num; linarith only) (by linarith only) (by norm_num)).radd
      (m2.mono (by norm_num; linarith only) (by linarith only) (by norm_num)) (by positivity) (by norm_num; linarith only [hk])
      (by norm_num; linarith only [hl]) (by linarith only [l0]) (by norm_num)).mono (by norm_num; linarith only) (by linarith only) (by norm_num)
  · have a1 := add rp rx p0 x0
    have a2 := add rp ry p0 y0
    have a3 := add rp rz p0 z0
    have K2 : k / 2 + 2 ^ 15 + 2 ^ 7 ≤ 2 ^ 47 := by norm_num; linarith only [hk]
    have L2 : l / 2 + 4 ≤ 2 ^ 10 := by norm_num; linarith only [hl]
    have m1 := a1.rmul b a2 K2 K2 L2 L2 (by norm_num) (by norm_num) (by norm_num) (nz (add_pos p0 x0) (add_pos p0 y0))
    have m2 := m1.rmul b a3 (by norm_num; linarith only [hk]) K2 (by norm_num; linarith only [hl]) L2 (by norm_num) (by norm_num) (by norm_num)
      (nz (mul_pos (add_pos p0 x0) (add_pos p0 y0)) (add_pos p0 z0))
    have d := pOne_wp.div b m2 (by norm_num) (by norm_num; linarith only [hk]) (by norm_num) (by norm_num; linarith only [hl]) (by norm_num) one_ne_zero
      (by positivity)
    exact (d.nrm (by norm_num; linarith only [hk]) (by norm_num; linarith only [hl])).mono (by norm_num; linarith only) le_rfl (by norm_num)

/-- `x`, `y`, `z`, `p`. -/
structure HV where
  x : Pair
  y : Pair
  z : Pair
  p : Pair

/-- The next ones. -/
def hMv (l : Pair) (h : HV) : HV := ⟨rAdd l h.x, rAdd l h.y, rAdd l h.z, rAdd l h.p⟩

open Mathri.Real

/-- The values at `z`. -/
structure HOk (k l N m σ z : ℝ) (h : HV) : Prop where
  hx : Wp k l 130 h.x (z - σ)
  hy : Wp k l 130 h.y (z - m * σ)
  hz : Wp k l 130 h.z z
  hp : Wp k l 130 h.p (z - N * σ)

/-- The two results of the roots at `z`. -/
structure RtOk (k l N m σ z : ℝ) (r : Pair × Pair) : Prop where
  hl : Wp (k + 2 ^ 18) (l + 10) 140 r.1 (nextZ m σ z - z)
  hd : Wp (3 / 2 * k + 2 ^ 19) (9 / 8) 198 r.2 (1 / dZ N m σ z)

theorem HOk.roots {N m σ z : ℝ} {h : HV} (b : Bool) (o : HOk k l N m σ z h) (s : StZ m σ z) (sx : σ < z) (hN : N < 1) (hk : k ≤ 2 ^ 43)
    (l0 : 0 ≤ l) (hl : l ≤ 2 ^ 8) : RtOk k l N m σ z (hRt b h.x h.y h.z h.p) := by
  have r := hRt_ok b o.hx o.hy o.hz o.hp (sub_pos.2 sx) s.y s.z0 (s.p hN) hk l0 hl
  refine ⟨?_, r.2⟩
  have := r.1
  rwa [show √z * (√(z - m * σ) + √(z - σ)) + √(z - σ) * √(z - m * σ) = nextZ m σ z - z by
    have := next_p (N := 0) s
    rw [zero_mul, sub_zero, sub_zero] at this
    rw [this]; ring] at this

/-- **The next values.** -/
theorem HOk.next {N m σ z : ℝ} {h : HV} {r : Pair × Pair} (o : HOk k l N m σ z h) (hr : RtOk k l N m σ z r) (s : StZ m σ z) (sx : σ < z) (hN : N < 1)
    (N1 : -1 ≤ N) (σ1 : σ ≤ 1) (hk : k ≤ 2 ^ 43) (l0 : 0 ≤ l) (hl : l ≤ 2 ^ 8) (hz : nextZ m σ z ≤ 2 ^ 100) : HOk (k + 2 ^ 19) (l + 12) N m σ (nextZ m σ z) (hMv r.1 h) := by
  have L0 : 0 ≤ nextZ m σ z - z := by
    have := next_p (N := 0) s
    rw [zero_mul, sub_zero, sub_zero] at this
    rw [this]; have := s.y; have := s.z0; have : 0 < z - σ := sub_pos.2 sx
    linarith only [(by positivity : 0 ≤ √(z - σ) * √(z - m * σ) + (√(z - σ) + √(z - m * σ)) * √z)]
  have lam := hr.hl.mono (k' := k + 2 ^ 18) (l' := l + 10) (n' := 140) le_rfl le_rfl le_rfl
  norm_num at hk hl
  have σ0 := s.s0
  have one : ∀ {q : Pair} {A : ℝ}, Wp k l 130 q A → 0 < A → A + (nextZ m σ z - z) ≤ 2 ^ 130 →
      Wp (k + 2 ^ 19) (l + 12) 130 (rAdd r.1 q) (A + (nextZ m σ z - z)) := fun {q A} h a0 hA => by
    have lo := h.lo.resolve_left a0.ne'
    rw [abs_of_pos a0] at lo
    have t := (lam.radd (h.mono (k' := k + 2 ^ 18) (l' := l + 10) (n' := 140) (by norm_num) (by linarith only) (by norm_num)) (mul_nonneg L0 a0.le)
      (by norm_num; linarith only [hk]) (by norm_num; linarith only [hl]) (by linarith only [l0]) (by norm_num)).mono (k' := k + 2 ^ 19) (l' := l + 12) (n' := 141)
      (by norm_num; linarith only) (by linarith only) le_rfl
    rw [add_comm (nextZ m σ z - z) A] at t
    have a1 := add_pos_of_pos_of_nonneg a0 L0
    exact t.size (.inr (by rw [abs_of_pos a1]; linarith only [lo, L0])) (by rw [abs_of_pos a1]; exact hA)
  have big : (2 : ℝ) ^ 100 + 1 ≤ 2 ^ 130 := by norm_num
  have mσ : 0 ≤ m * σ := mul_nonneg s.m0 σ0
  have Nσ : -1 ≤ N * σ := by
    have := mul_le_mul_of_nonneg_right N1 σ0
    linarith only [this, σ1]
  have a := one o.hx (sub_pos.2 sx) (by linarith only [hz, big, σ0])
  have c := one o.hy s.y (by linarith only [hz, big, mσ])
  have d := one o.hz s.z0 (by linarith only [hz, big])
  have e := one o.hp (s.p hN) (by linarith only [hz, big, Nσ])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [show z - σ + (nextZ m σ z - z) = nextZ m σ z - σ by ring] at a
  · rwa [show z - m * σ + (nextZ m σ z - z) = nextZ m σ z - m * σ by ring] at c
  · rwa [show z + (nextZ m σ z - z) = nextZ m σ z by ring] at d
  · rwa [show z - N * σ + (nextZ m σ z - z) = nextZ m σ z - N * σ by ring] at e

end Mathri.Special.Ellint3.F64
