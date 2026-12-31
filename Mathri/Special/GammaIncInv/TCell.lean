/-
The certificate of `TNear.step` (`TReal.lean`) for all `a ∈ [0, 1]` at once: `X` is a polynomial with integer coefficients (`LP` of
`LowCell.lean`) in `w, z ∈ [-2, 2]`, `a = (2 + w)/4` and `y = (tm + th·z)/q₀`. The derivative of `Ψ` in `y` is rational: its bound is
checked as in `LowCell.lean` (`ok`). In the middle of the piece `Ψ` is a function of `a` alone, with a rational second derivative; it is
bounded from that and its values at `a = 0` and `1`, where a logarithm each is enclosed (`okB`).
-/
module

public import Mathri.Special.GammaIncInv.LowCell
public import Mathri.Special.GammaIncInv.TReal
public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridRuntime
import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.TC

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb FloatLib.Numerics Set

/-! ## Along `y` -/

/-- `4·2^k·th·R·R'·∂Ψ/∂y`, but for the scales of `R` and `R'`. -/
def num (P : LP) : Poly :=
  let s := pmap rder P.Q
  let ss := pprod s s
  padd (pmap (rsc P.q0) (padd (padd (pt (-2 * 2 ^ P.k) (2 ^ P.k) ss) (pmap (rsc (-4)) (pprod ss P.Q)))
      (pmap (rsc (4 * 2 ^ P.k)) (pprod (pmap rder s) P.Q))))
    (pmap (rsc (4 * 2 ^ P.k * P.th)) (pprod s P.Q))

/-- A bound of the sum of the magnitudes of the coefficients of `num`. -/
def numB (P : LP) : ℕ :=
  let r := pn P.Q
  let s := pn (pmap rder P.Q)
  let u := pn (pmap rder (pmap rder P.Q))
  (P.q0 : Int).natAbs * (((-2 * 2 ^ P.k : Int).natAbs + (2 ^ P.k : Int).natAbs) * (s * s) + (-4 : Int).natAbs * (s * s * r) +
    (4 * 2 ^ P.k : Int).natAbs * (u * r)) + (4 * 2 ^ P.k * P.th : Int).natAbs * (s * r)

/-- The value of `num` at `z = X`, `w = Y`. -/
def numV (P : LP) (X Y : Int) : Int :=
  let r := pack X Y P.Q
  let s := pack X Y (pmap rder P.Q)
  let u := pack X Y (pmap rder (pmap rder P.Q))
  P.q0 * (2 ^ P.k * (Y - 2) * (s * s) - 4 * (s * s * r) + 4 * 2 ^ P.k * (u * r)) + 4 * 2 ^ P.k * P.th * (s * r)

/-- `num` by its digits in base `2^(b+1)`; `m` is at least the length of a row. -/
def numU (P : LP) (b m : ℕ) : Poly :=
  unpack (2 ^ b) (2 ^ ((b + 1) * (3 * m) - 1)) (3 * P.Q.length + 1) (3 * m) (numV P (2 ^ (b + 1)) (2 ^ ((b + 1) * (3 * m))))

/-- `R` and `R'` are positive, `R ≥ 3/5`, and `|∂Ψ/∂y| ≤ 2^-d`; `m` is the length of a row. -/
def ok (P : LP) (d m : ℕ) : Bool :=
  let r := plow (pE P.Q)
  let s := plow (pE (pmap rder P.Q))
  let b := Nat.log2 (numB P) + 1
  decide (0 < P.th) && decide (0 < P.q0) && decide (3 * 2 ^ P.k ≤ 5 * r) && decide (0 < s) &&
    (decide (2 ≤ m) && P.Q.all (fun r => decide (r.length ≤ m)) && decide (numB P < 2 ^ b)) &&
    decide ((2 ^ d * pmag (pE (numU P b m)) : ℤ) ≤ 4 * 2 ^ P.k * P.th * r * s)

theorem ev_num (P : LP) (w x : ℝ) : ev (num P) w x = P.q0 * (2 ^ P.k * (w - 2) * (ev (pmap rder P.Q) w x * ev (pmap rder P.Q) w x) -
      4 * (ev (pmap rder P.Q) w x * ev (pmap rder P.Q) w x * ev P.Q w x) +
      4 * 2 ^ P.k * (ev (pmap rder (pmap rder P.Q)) w x * ev P.Q w x)) +
    4 * 2 ^ P.k * P.th * (ev (pmap rder P.Q) w x * ev P.Q w x) := by
  simp only [num, ev_padd, ev_sc, ev_pt, ev_pprod]; push_cast; ring

theorem pack_num (P : LP) (X Y : Int) : pack X Y (num P) = numV P X Y := by
  have h : ((pack X Y (num P) : Int) : ℝ) = (numV P X Y : Int) := by
    rw [pack_cast, ev_num]; simp only [numV]; push_cast; simp only [pack_cast]
  exact_mod_cast h

variable {P : LP} {d m : ℕ}

theorem PB_num (h : P.Q.all (fun r => decide (r.length ≤ m)) = true) (hm : 2 ≤ m) : PB (3 * P.Q.length + 1) (3 * m) (numB P) (num P) := by
  have q := PB.self P.Q m h
  have s := LP.PB_rder q
  have u := LP.PB_rder s
  have ss := s.prod s
  have t := (((ss.pt (-2 * 2 ^ P.k) (2 ^ P.k)).add ((ss.prod q).sc (-4))).add ((u.prod q).sc (4 * 2 ^ P.k))).sc (P.q0 : Int)
  exact (t.add ((s.prod q).sc (4 * 2 ^ P.k * P.th : Int))).mono (by omega) (by omega) le_rfl

theorem ev_numU {b : ℕ} (h : P.Q.all (fun r => decide (r.length ≤ m)) = true) (hm : 2 ≤ m) (hB : numB P < 2 ^ b) (w x : ℝ) :
    ev (numU P b m) w x = ev (num P) w x := by
  have e1 : (2 : Int) * 2 ^ b = 2 ^ (b + 1) := by ring
  have e2 : (2 : Int) * 2 ^ ((b + 1) * (3 * m) - 1) = 2 ^ ((b + 1) * (3 * m)) := by
    rw [← pow_succ']; congr 1
    have : 0 < (b + 1) * (3 * m) := by positivity
    omega
  have k := ev_unpack (h := 2 ^ b) (H := 2 ^ ((b + 1) * (3 * m) - 1)) (m := 3 * m) (by positivity) (by rw [e1, e2, ← pow_mul]) w x
    (3 * P.Q.length + 1) (num P) ((PB_num h hm).small (by exact_mod_cast hB))
  rw [e1, e2, pack_num] at k
  exact k

theorem of_ok (h : ok P d m = true) : 0 < P.th ∧ 0 < P.q0 ∧ 3 * 2 ^ P.k ≤ 5 * plow (pE P.Q) ∧ 0 < plow (pE (pmap rder P.Q)) ∧
    ∃ M : ℕ, (∀ w x : ℝ, |w| ≤ 2 → |x| ≤ 2 → |ev (num P) w x| ≤ M) ∧
    (2 ^ d * M : ℤ) ≤ 4 * 2 ^ P.k * P.th * plow (pE P.Q) * plow (pE (pmap rder P.Q)) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h3⟩, h5⟩, h6⟩, ⟨m0, g1⟩, g2⟩, h7⟩ := h
  exact ⟨h1, h3, h5, h6, _, fun w x hw hx => by rw [← ev_numU g1 m0 g2]; exact abs_ev_le hw hx _, h7⟩

theorem R_ge (h : ok P d m = true) {w y : ℝ} (hw : |w| ≤ 2) (hy : y ∈ Icc P.lo P.hi) : 3 / 5 ≤ P.R w y := by
  obtain ⟨h1, h3, h5, -⟩ := of_ok h
  have k := plow_le hw (LP.abs_z h1 h3 hy) P.Q
  have h5' : (3 * 2 ^ P.k : ℝ) ≤ 5 * plow (pE P.Q) := by exact_mod_cast h5
  rw [LP.R, le_div_iff₀ (by positivity)]
  linarith only [k, h5']

theorem R1_ge (h : ok P d m = true) {w y : ℝ} (hw : |w| ≤ 2) (hy : y ∈ Icc P.lo P.hi) :
    (plow (pE (pmap rder P.Q)) : ℝ) / 2 ^ P.k * (P.q0 / P.th) ≤ P.R1 w y := by
  obtain ⟨h1, h3, -⟩ := of_ok h
  have k := plow_le hw (LP.abs_z h1 h3 hy) (pmap rder P.Q)
  rw [LP.R1]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right k (by positivity)) (by positivity)

theorem R1_pos (h : ok P d m = true) {w y : ℝ} (hw : |w| ≤ 2) (hy : y ∈ Icc P.lo P.hi) : 0 < P.R1 w y := by
  refine lt_of_lt_of_le ?_ (R1_ge h hw hy)
  obtain ⟨h1, h3, -, h6, -⟩ := of_ok h
  have h1' : (0 : ℝ) < P.th := by exact_mod_cast h1
  have h3' : (0 : ℝ) < P.q0 := by exact_mod_cast h3
  have h6' : (0 : ℝ) < plow (pE (pmap rder P.Q)) := by exact_mod_cast h6
  positivity

private theorem combine {r s u K q0 th w : ℝ} (hr : 0 < r) (hs : 0 < s) (hK : 0 < K) (ht : 0 < th) :
    ((2 + w) / 4 - 1) * (s / K * (q0 / th) / (r / K)) - s / K * (q0 / th) + u / K * (q0 / th) * (q0 / th) / (s / K * (q0 / th)) + 1 =
      (q0 * (K * (w - 2) * (s * s) - 4 * (s * s * r) + 4 * K * (u * r)) + 4 * K * th * (s * r)) / (4 * K * th * r * s) := by
  field_simp; ring

/-- The middle of the piece. -/
noncomputable def mid (P : LP) : ℝ := P.tm / P.q0

theorem abs_sub_mid (h3 : 0 < P.q0) {y : ℝ} (hy : y ∈ Icc P.lo P.hi) : |y - mid P| ≤ 2 * P.th / P.q0 := by
  have h3' : (0 : ℝ) < P.q0 := by exact_mod_cast h3
  obtain ⟨l, u⟩ := hy
  rw [LP.lo, sub_div] at l
  rw [LP.hi, add_div] at u
  rw [mid, abs_le]; constructor <;> linarith only [l, u]

theorem mid_mem (P : LP) : mid P ∈ Icc P.lo P.hi := by
  unfold mid LP.lo LP.hi
  constructor
  · exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) P.th]) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) P.th]) (Nat.cast_nonneg _)

/-- `Ψ` over the piece. -/
theorem psi_sub (h : ok P d m = true) {w y : ℝ} (hw : |w| ≤ 2) (hy : y ∈ Icc P.lo P.hi) :
    |psiT ((2 + w) / 4) y (P.R w y) (P.R1 w y) - psiT ((2 + w) / 4) (mid P) (P.R w (mid P)) (P.R1 w (mid P))| ≤
      1 / 2 ^ d * (2 * P.th / P.q0) := by
  obtain ⟨h1, h3, h5, h6, M, hM, h7⟩ := of_ok h
  have th0 : (0 : ℝ) < P.th := by exact_mod_cast h1
  have q00 : (0 : ℝ) < P.q0 := by exact_mod_cast h3
  have K0 : (0 : ℝ) < 2 ^ P.k := by positivity
  have r0 : (0 : ℝ) < plow (pE P.Q) := by
    have h5' : (3 * 2 ^ P.k : ℝ) ≤ 5 * plow (pE P.Q) := by exact_mod_cast h5
    linarith only [h5', K0]
  have s0 : (0 : ℝ) < plow (pE (pmap rder P.Q)) := by exact_mod_cast h6
  have x0 : ∀ y ∈ Icc P.lo P.hi, 0 < P.R w y := fun y hy => by linarith only [R_ge h hw hy]
  have dP : ∀ y ∈ Icc P.lo P.hi, HasDerivWithinAt (fun y => psiT ((2 + w) / 4) y (P.R w y) (P.R1 w y))
      (((2 + w) / 4 - 1) * (P.R1 w y / P.R w y) - P.R1 w y + P.R2 w y / P.R1 w y + 1) (Icc P.lo P.hi) y := fun y hy =>
    (((((((P.hasDerivAt_R w y).log (x0 y hy).ne').const_mul ((2 + w) / 4 - 1)).sub (P.hasDerivAt_R w y)).add
      ((P.hasDerivAt_R1 w y).log (R1_pos h hw hy).ne')).add (hasDerivAt_id y))).hasDerivWithinAt
  have B : ∀ y ∈ Icc P.lo P.hi, ‖((2 + w) / 4 - 1) * (P.R1 w y / P.R w y) - P.R1 w y + P.R2 w y / P.R1 w y + 1‖ ≤ 1 / 2 ^ d := fun y hy => by
    have z2 := LP.abs_z h1 h3 hy
    have hr := plow_le hw z2 P.Q
    have hs := plow_le hw z2 (pmap rder P.Q)
    have r1 := r0.trans_le hr
    have s1 := s0.trans_le hs
    rw [Real.norm_eq_abs, LP.R, LP.R1, LP.R2, combine r1 s1 K0 th0, ← ev_num, abs_div, abs_of_pos (by positivity : (0 : ℝ) <
      4 * 2 ^ P.k * P.th * ev P.Q w (P.z y) * ev (pmap rder P.Q) w (P.z y)), div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have k1 := hM w (P.z y) hw z2
    have k2 : (2 ^ d * M : ℝ) ≤ 4 * 2 ^ P.k * P.th * plow (pE P.Q) * plow (pE (pmap rder P.Q)) := by exact_mod_cast h7
    have k3 : (4 * 2 ^ P.k * P.th * plow (pE P.Q) * plow (pE (pmap rder P.Q)) : ℝ) ≤
        4 * 2 ^ P.k * P.th * ev P.Q w (P.z y) * ev (pmap rder P.Q) w (P.z y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) hs s0.le (by positivity)
    have k4 := mul_le_mul_of_nonneg_right k1 (by positivity : (0 : ℝ) ≤ 2 ^ d)
    linarith only [k2, k3, k4]
  have k := (convex_Icc P.lo P.hi).norm_image_sub_le_of_norm_hasDerivWithin_le dP B (mid_mem P) hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at k
  exact k.trans (mul_le_mul_of_nonneg_left (abs_sub_mid h3 hy) (by positivity))

/-! ## In the middle, along `a` -/

/-- `R` and `R'` in the middle. -/
def r0 (P : LP) : Row := pat 0 P.Q
def s0 (P : LP) : Row := pat 0 (pmap rder P.Q)

/-- `4K·r²·s²·∂²Ψ/∂w²`. -/
def num2 (K : Int) (r s : Row) : Row :=
  let r1 := rder r
  let r2 := rder r1
  let s1 := rder s
  let ss := rprod s s
  radd (radd (rsc (2 * K) (rprod (rprod r r1) ss)) (rprod (rprod [-2 * K, K] (radd (rprod r2 r) (rsc (-1) (rprod r1 r1)))) ss))
    (radd (rsc (-4) (rprod (rprod r2 (rprod r r)) ss)) (rsc (4 * K) (rprod (radd (rprod (rder s1) s) (rsc (-1) (rprod s1 s1))) (rprod r r))))

theorem rv_num2 (K : Int) (r s : Row) (w : ℝ) : rv (num2 K r s) w =
    2 * K * (rv r w * rv (rder r) w * (rv s w * rv s w)) +
    (w - 2) * K * (rv (rder (rder r)) w * rv r w - rv (rder r) w * rv (rder r) w) * (rv s w * rv s w) -
    4 * (rv (rder (rder r)) w * (rv r w * rv r w) * (rv s w * rv s w)) +
    4 * K * ((rv (rder (rder s)) w * rv s w - rv (rder s) w * rv (rder s) w) * (rv r w * rv r w)) := by
  simp only [num2, rv_radd, rv_rsc, rv_rprod, rv]; push_cast; ring

/-- `Ψ` at an end from an enclosure of the logarithm of `ρ`; `v = x/2^k - y`. -/
def endOK (ρ v : ℚ) (n p g : ℕ) : Bool :=
  let I := Enclosure.BinaryGrid.log ρ n p
  decide (0 < ρ) && decide (v - 1 / 2 ^ g ≤ I.lo) && decide (I.hi ≤ v + 1 / 2 ^ g)

/-- `|Ψ| ≤ 2^-g + 2·2^-e` in the middle. -/
def okB (P : LP) (e g n p : ℕ) : Bool :=
  let r := r0 P
  let s := s0 P
  let rl := rlow (rE r)
  let sl := rlow (rE s)
  let y : ℚ := P.tm / P.q0
  decide (0 < rl) && decide (0 < sl) && decide ((2 ^ e * rmag (rE (num2 (2 ^ P.k) r s)) : ℤ) ≤ 4 * 2 ^ P.k * (rl * rl) * (sl * sl)) &&
    endOK (rat (-2) s * P.q0 / (P.th * rat (-2) r)) (rat (-2) r / 2 ^ P.k - y) n p g &&
    endOK (rat 2 s * P.q0 / (P.th * 2 ^ P.k)) (rat 2 r / 2 ^ P.k - y) n p g

theorem endOK_spec {ρ v : ℚ} {n p g : ℕ} (h : endOK ρ v n p g = true) : (0 : ℝ) < ρ ∧ |Real.log ρ - v| ≤ 1 / 2 ^ g := by
  simp only [endOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have k := Enclosure.BinaryGrid.contains_log ρ n p h0
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h1' h2'
  refine ⟨by exact_mod_cast h0, ?_⟩
  rw [abs_le]; constructor <;> linarith only [k.1, k.2, h1', h2']

theorem R_mid (h3 : 0 < P.q0) (w : ℝ) : P.R w (mid P) = rv (r0 P) w / 2 ^ P.k ∧
    P.R1 w (mid P) = rv (s0 P) w / 2 ^ P.k * (P.q0 / P.th) := by
  have h3' : (P.q0 : ℝ) ≠ 0 := by exact_mod_cast h3.ne'
  have e : P.z (mid P) = ((0 : Int) : ℝ) := by rw [LP.z, mid, mul_div_cancel₀ _ h3']; simp
  simp only [LP.R, LP.R1, e, r0, s0, rv_pat, and_self]

private theorem combine2 {r r1 r2 s s1 s2 K w : ℝ} (hr : 0 < r) (hs : 0 < s) (hK : 0 < K) :
    1 / 4 * (r1 / r) + (1 / 4 * (r1 / r) + ((2 + w) / 4 - 1) * ((r2 * r - r1 * r1) / r ^ 2)) - r2 / K + (s2 * s - s1 * s1) / s ^ 2 =
      (2 * K * (r * r1 * (s * s)) + (w - 2) * K * (r2 * r - r1 * r1) * (s * s) - 4 * (r2 * (r * r) * (s * s)) +
        4 * K * ((s2 * s - s1 * s1) * (r * r))) / (4 * K * (r * r) * (s * s)) := by
  field_simp; ring

theorem psi_mid {e g n p : ℕ} (h1 : 0 < P.th) (h3 : 0 < P.q0) (h : okB P e g n p = true) {w : ℝ} (hw : |w| ≤ 2) :
    |psiT ((2 + w) / 4) (mid P) (P.R w (mid P)) (P.R1 w (mid P))| ≤ 1 / 2 ^ g + 2 * (1 / 2 ^ e) := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := h
  have th0 : (0 : ℝ) < P.th := by exact_mod_cast h1
  have q00 : (0 : ℝ) < P.q0 := by exact_mod_cast h3
  have K0 : (0 : ℝ) < 2 ^ P.k := by positivity
  have lr : ∀ w : ℝ, |w| ≤ 2 → (rlow (rE (r0 P)) : ℝ) ≤ rv (r0 P) w := fun w hw => rlow_le hw _
  have ls : ∀ w : ℝ, |w| ≤ 2 → (rlow (rE (s0 P)) : ℝ) ≤ rv (s0 P) w := fun w hw => rlow_le hw _
  have b1' : (0 : ℝ) < rlow (rE (r0 P)) := by exact_mod_cast b1
  have b2' : (0 : ℝ) < rlow (rE (s0 P)) := by exact_mod_cast b2
  have em : (((P.tm : ℚ) / P.q0 : ℚ) : ℝ) = mid P := by rw [mid]; push_cast; rfl
  have q0t : (0 : ℝ) < P.q0 / P.th := by positivity
  obtain ⟨-, c1⟩ := endOK_spec b4
  obtain ⟨-, c2⟩ := endOK_spec b5
  rw [(R_mid h3 w).1, (R_mid h3 w).2]
  have E : |(-2 : ℝ)| ≤ 2 := by norm_num
  have E' : |(2 : ℝ)| ≤ 2 := by norm_num
  have p1 := b1'.trans_le (lr _ E)
  have p2 := b2'.trans_le (ls _ E)
  have p3 := b1'.trans_le (lr _ E')
  have p4 := b2'.trans_le (ls _ E')
  refine abs_le_of_deriv2 (f := fun w => psiT ((2 + w) / 4) (mid P) (rv (r0 P) w / 2 ^ P.k) (rv (s0 P) w / 2 ^ P.k * (P.q0 / P.th)))
    (f' := fun w => 1 / 4 * Real.log (rv (r0 P) w / 2 ^ P.k) + ((2 + w) / 4 - 1) * (rv (rder (r0 P)) w / rv (r0 P) w) -
      rv (rder (r0 P)) w / 2 ^ P.k + rv (rder (s0 P)) w / rv (s0 P) w)
    (f'' := fun w => 1 / 4 * (rv (rder (r0 P)) w / rv (r0 P) w) + (1 / 4 * (rv (rder (r0 P)) w / rv (r0 P) w) +
      ((2 + w) / 4 - 1) * ((rv (rder (rder (r0 P))) w * rv (r0 P) w - rv (rder (r0 P)) w * rv (rder (r0 P)) w) / rv (r0 P) w ^ 2)) -
      rv (rder (rder (r0 P))) w / 2 ^ P.k +
      (rv (rder (rder (s0 P))) w * rv (s0 P) w - rv (rder (s0 P)) w * rv (rder (s0 P)) w) / rv (s0 P) w ^ 2)
    ?_ ?_ ?_ ?_ ?_ (abs_le.1 hw)
  · intro w hw
    have r0' := b1'.trans_le (lr w (abs_le.2 hw))
    have s0' := b2'.trans_le (ls w (abs_le.2 hw))
    have dA : HasDerivAt (fun w : ℝ => (2 + w) / 4 - 1) (1 / 4) w := (((hasDerivAt_id w).const_add 2).div_const 4).sub_const 1
    have dr := (hasDerivAt_rv (r0 P) w).div_const ((2 : ℝ) ^ P.k)
    have ds := ((hasDerivAt_rv (s0 P) w).div_const ((2 : ℝ) ^ P.k)).mul_const ((P.q0 : ℝ) / P.th)
    refine ((((dA.mul (dr.log (by positivity))).sub dr).add (ds.log (by positivity))).add_const (mid P)).congr_deriv ?_
    field_simp
  · intro w hw
    have r0' := b1'.trans_le (lr w (abs_le.2 hw))
    have s0' := b2'.trans_le (ls w (abs_le.2 hw))
    have dA : HasDerivAt (fun w : ℝ => (2 + w) / 4 - 1) (1 / 4) w := (((hasDerivAt_id w).const_add 2).div_const 4).sub_const 1
    have dr := (hasDerivAt_rv (r0 P) w).div_const ((2 : ℝ) ^ P.k)
    have dr1 := hasDerivAt_rv (rder (r0 P)) w
    have dr2 := dr1.div (hasDerivAt_rv (r0 P) w) r0'.ne'
    have ds := (hasDerivAt_rv (rder (s0 P)) w).div (hasDerivAt_rv (s0 P) w) s0'.ne'
    refine ((((dr.log (by positivity)).const_mul (1 / 4)).add (dA.mul dr2)).sub (dr1.div_const ((2 : ℝ) ^ P.k))).add ds |>.congr_deriv ?_
    have e : rv (rder (r0 P)) w / 2 ^ P.k / (rv (r0 P) w / 2 ^ P.k) = rv (rder (r0 P)) w / rv (r0 P) w := by field_simp
    rw [e, Pi.div_apply]
  · intro w hw
    have r0' := lr w (abs_le.2 hw)
    have s0' := ls w (abs_le.2 hw)
    have r1 := b1'.trans_le r0'
    have s1 := b2'.trans_le s0'
    have hm := abs_rv_le (abs_le.2 hw) (num2 (2 ^ P.k) (r0 P) (s0 P))
    rw [rv_num2] at hm
    push_cast at hm
    rw [combine2 r1 s1 K0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * 2 ^ P.k * (rv (r0 P) w * rv (r0 P) w) * (rv (s0 P) w * rv (s0 P) w)),
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have b3' : (2 ^ e * rmag (rE (num2 (2 ^ P.k) (r0 P) (s0 P))) : ℝ) ≤ 4 * 2 ^ P.k * (rlow (rE (r0 P)) * rlow (rE (r0 P))) *
      (rlow (rE (s0 P)) * rlow (rE (s0 P))) := by exact_mod_cast b3
    have k3 : (4 * 2 ^ P.k * (rlow (rE (r0 P)) * rlow (rE (r0 P))) * (rlow (rE (s0 P)) * rlow (rE (s0 P))) : ℝ) ≤
        4 * 2 ^ P.k * (rv (r0 P) w * rv (r0 P) w) * (rv (s0 P) w * rv (s0 P) w) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_self_le_mul_self b1'.le r0') (by positivity)) (mul_self_le_mul_self b2'.le s0')
        (mul_self_nonneg _) (by positivity)
    have k4 := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ 2 ^ e)
    linarith only [b3', k3, k4]
  · refine le_of_eq_of_le (congrArg _ ?_) c1
    have i := rv_rat (-2) (r0 P)
    have j := rv_rat (-2) (s0 P)
    push_cast at i j em ⊢
    rw [← i, ← j, em, psiT]
    have l : Real.log (rv (s0 P) (-2) * P.q0 / (P.th * rv (r0 P) (-2))) =
        Real.log (rv (s0 P) (-2) / 2 ^ P.k * (P.q0 / P.th)) - Real.log (rv (r0 P) (-2) / 2 ^ P.k) := by
      rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
    rw [l]; ring
  · refine le_of_eq_of_le (congrArg _ ?_) c2
    have i := rv_rat 2 (r0 P)
    have j := rv_rat 2 (s0 P)
    push_cast at i j em ⊢
    rw [← i, ← j, em, psiT]
    have l : rv (s0 P) 2 * P.q0 / (P.th * 2 ^ P.k) = rv (s0 P) 2 / 2 ^ P.k * (P.q0 / P.th) := by field_simp
    rw [l]; ring

/-! ## The piece and its joints -/

/-- The whole check: `|Ψ| ≤ 2^-33`. -/
def cell (P : LP) (d m e g n p : ℕ) : Bool :=
  ok P d m && okB P e g n p && decide ((1 / 2 ^ g + 2 * (1 / 2 ^ e) + 1 / 2 ^ d * (2 * P.th / P.q0) : ℚ) ≤ 1 / 2 ^ 33)

theorem psi_le {e g n p : ℕ} (h : cell P d m e g n p = true) {w y : ℝ} (hw : |w| ≤ 2) (hy : y ∈ Icc P.lo P.hi) :
    |psiT ((2 + w) / 4) y (P.R w y) (P.R1 w y)| ≤ 1 / 2 ^ 33 := by
  simp only [cell, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨t0, q0, -⟩ := of_ok h1
  have k1 := psi_sub h1 hw hy
  have k2 := psi_mid t0 q0 h2 hw
  have h3' := (Rat.cast_le (K := ℝ)).2 h3
  push_cast at h3'
  have k3 := abs_sub_abs_le_abs_sub (psiT ((2 + w) / 4) y (P.R w y) (P.R1 w y)) (psiT ((2 + w) / 4) (mid P) (P.R w (mid P)) (P.R1 w (mid P)))
  linarith only [k1, k2, k3, h3']

/-- `P` ends where `P'` begins, with the same `X`. -/
def join (P P' : LP) : Bool :=
  decide (P.k = P'.k) && decide (0 < P.th) && decide (0 < P.q0) && decide (0 < P'.th) && decide (0 < P'.q0) &&
  decide (((P.tm + 2 * P.th) * P'.q0 : ℤ) = (P'.tm - 2 * P'.th) * P.q0) &&
  (radd (pat 2 P.Q) (rsc (-1) (pat (-2) P'.Q))).all (fun c => decide (c = 0))

theorem rv_zero (w : ℝ) : ∀ p : Row, p.all (fun c => decide (c = 0)) = true → rv p w = 0
  | [], _ => rfl
  | c :: p, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [rv, h.1, rv_zero w p h.2]; simp

theorem join_spec {P P' : LP} (h : join P P' = true) (w : ℝ) : P.hi = P'.lo ∧ P.R w P.hi = P'.R w P'.lo := by
  simp only [join, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have t0 : (P.th : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  have q0 : (P.q0 : ℝ) ≠ 0 := by exact_mod_cast h3.ne'
  have t1 : (P'.th : ℝ) ≠ 0 := by exact_mod_cast h4.ne'
  have q1 : (P'.q0 : ℝ) ≠ 0 := by exact_mod_cast h5.ne'
  have h6' : ((P.tm + 2 * P.th) * P'.q0 : ℝ) = (P'.tm - 2 * P'.th) * P.q0 := by exact_mod_cast h6
  refine ⟨by rw [LP.hi, LP.lo, div_eq_div_iff q0 q1]; exact h6', ?_⟩
  have e1 : P.z P.hi = ((2 : Int) : ℝ) := by rw [LP.z, LP.hi, mul_div_cancel₀ _ q0]; push_cast; field_simp; ring
  have e2 : P'.z P'.lo = ((-2 : Int) : ℝ) := by rw [LP.z, LP.lo, mul_div_cancel₀ _ q1]; push_cast; field_simp; ring
  have k := rv_zero w _ h7
  rw [rv_radd, rv_rsc, rv_pat, rv_pat] at k
  push_cast at k e1 e2
  rw [LP.R, LP.R, e1, e2, h1]
  congr 1
  linarith only [k]

/-- The step of `TNear` over the piece. -/
theorem near {e g n p : ℕ} (h : cell P d m e g n p = true) {w a τ : ℝ} (hw : |w| ≤ 2) (ea : a = (2 + w) / 4) (ha : 0 < a)
    (H : TNear (101 / 100 * (1 / 2 ^ 33)) τ a P.hi (P.R w P.hi)) {y : ℝ} (hy : y ∈ Icc P.lo P.hi) :
    TNear (101 / 100 * (1 / 2 ^ 33)) τ a y (P.R w y) := by
  have h1 : ok P d m = true := by simp only [cell, Bool.and_eq_true] at h; exact h.1.1
  exact TNear.step (X' := P.R1 w) ha (by norm_num) le_rfl (fun y _ => P.hasDerivAt_R w y) (fun y hy => by linarith only [R_ge h1 hw hy])
    (fun y hy => R1_pos h1 hw hy) (fun y hy => by rw [ea]; exact psi_le h hw hy) H hy

end Mathri.Special.GammaIncInv.TC
