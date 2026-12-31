/-
The certificate of `Near.step` (`Low.lean`) for all `a` of an interval at once: `R` is a polynomial with integer coefficients in two
variables `w, z ∈ [-2, 2]`, `a = (am + ah·w)/q₁` and `t = (tm + th·z)/q₀`. The kernel expands the derivative of `Ψ` times `R·S`, and
bounds it by its coefficients in the basis of `Cheb.lean` (`LP.ok`). Two pieces join where `R` and `R'` agree (`LP.join`).
-/
module

public import Mathri.Special.GammaIncInv.Pack
public import Mathri.Special.GammaIncInv.Low
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb Set

/-- A lower bound, on a polynomial in the basis. -/
def plow : Poly → Int
  | [] => 0
  | r :: p => rlow r - pmag2 p

theorem plow_le {t z : ℝ} (ht : |t| ≤ 2) (hz : |z| ≤ 2) (p : Poly) : (plow (pE p) : ℝ) ≤ ev p t z := by
  obtain ⟨bt, B⟩ := basis_exists ht
  obtain ⟨bz, Z⟩ := basis_exists hz
  rw [← ev2_pE B Z p]
  cases pE p with
  | nil => simp [plow, ev2]
  | cons r q =>
    simp only [plow, ev2, B.zero, mul_one]
    push_cast
    have h1 := (abs_le.1 (ev2_mag2 B Z 0 q)).1
    have h2 : (rlow r : ℝ) ≤ re bz 0 r := by
      cases r with
      | nil => simp [rlow, re]
      | cons a s =>
        simp only [rlow, re, Z.zero, mul_one]
        push_cast
        have := (abs_le.1 (re_mag2 Z 0 s)).1
        linarith only [this]
    linarith only [h1, h2]

/-- A piece: `R = Q(w, z)/2^k`, `w` the outer variable. -/
structure LP where
  k : ℕ
  tm : ℕ
  th : ℕ
  q0 : ℕ
  Q : Poly

/-- An interval of `a`. -/
structure AI where
  am : ℕ
  ah : ℕ
  q1 : ℕ

namespace LP

/-- `th·S`. -/
def S (P : LP) : Poly := padd (pmap (rsc P.th) P.Q) (pz P.tm P.th (pmap rder P.Q))

/-- `th·2^k·q₁·R·S·Ψ'`, but for the scales of `R` and `S`. -/
def num (I : AI) (P : LP) : Poly :=
  let S := P.S
  padd (pmap (rsc (P.q0 * 2 ^ P.k : ℕ)) (padd (pt (I.am - I.q1) I.ah (pprod (pmap rder P.Q) S)) (pmap (rsc I.q1) (pprod (pmap rder S) P.Q))))
    (pt (-(I.am + I.q1)) (-I.ah) (pprod (pprod S S) P.Q))

/-- A bound of the sum of the magnitudes of the coefficients of `num`. -/
def numB (I : AI) (P : LP) : ℕ :=
  let r := pn P.Q
  let s := pn P.S
  P.q0 * 2 ^ P.k * (((I.am - I.q1 : Int).natAbs + (I.ah : Int).natAbs) * (pn (pmap rder P.Q) * s) + I.q1 * (pn (pmap rder P.S) * r)) +
    ((-(I.am + I.q1) : Int).natAbs + (-I.ah : Int).natAbs) * (s * s * r)

/-- The value of `num` at `z = X`, `w = Y`. -/
def numV (I : AI) (P : LP) (X Y : Int) : Int :=
  let r := pack X Y P.Q
  let s := pack X Y P.S
  P.q0 * 2 ^ P.k * ((I.am - I.q1 + I.ah * Y) * (pack X Y (pmap rder P.Q) * s) + I.q1 * (pack X Y (pmap rder P.S) * r)) -
    (I.am + I.q1 + I.ah * Y) * (s * s * r)

/-- `num` by its digits in base `2^(b+1)`; `m` is at least the length of a row. -/
def numU (I : AI) (P : LP) (b m : ℕ) : Poly :=
  unpack (2 ^ b) (2 ^ ((b + 1) * (3 * m) - 1)) (3 * P.Q.length + 1) (3 * m) (numV I P (2 ^ (b + 1)) (2 ^ ((b + 1) * (3 * m))))

/-- `R ≥ r/2^k`, `th·S ≥ s/2^k`, `|Ψ'| ≤ 2^-d`; `m` is the length of a row. -/
def ok (I : AI) (d m : ℕ) (P : LP) : Bool :=
  let r := plow (pE P.Q)
  let s := plow (pE P.S)
  let b := Nat.log2 (P.numB I) + 1
  decide (0 < P.th) && decide (2 * P.th ≤ P.tm) && decide (0 < P.q0) && decide (0 < I.q1) && decide (0 < r) && decide (0 < s) &&
    (decide (2 ≤ m) && P.Q.all (fun r => decide (r.length ≤ m)) && decide (P.numB I < 2 ^ b)) &&
    decide ((2 ^ d * pmag (pE (P.numU I b m)) : ℤ) ≤ P.th * 2 ^ P.k * I.q1 * r * s)

/-- `R` and `R'` at `z = -2` are those of `P'` at `z = 2`, for the same step of `t` or another by a power of two. -/
def join (P' P : LP) (e : ℕ) : Bool :=
  decide (P.k = P'.k + e) && decide ((P'.tm + 2 * P'.th) * P.q0 = (P.tm - 2 * P.th) * P'.q0) &&
  decide (pmap (fun r => [2 ^ e * rat 2 r]) P'.Q = pmap (fun r => [rat (-2) r]) P.Q) &&
  decide (pmap (fun r => [2 ^ e * (P'.q0 * P.th : ℕ) * rat 2 (rder r)]) P'.Q =
    pmap (fun r => [(P.q0 * P'.th : ℕ) * rat (-2) (rder r)]) P.Q)

/-- The first piece begins at `t = 0` with `R = 1`. -/
def first (P : LP) : Bool :=
  decide (P.tm = 2 * P.th) && decide (∀ r ∈ P.Q.tail, rat (-2) r = 0) && decide (rat (-2) P.Q.headI = 2 ^ P.k)

noncomputable section

def z (P : LP) (t : ℝ) : ℝ := (P.q0 * t - P.tm) / P.th
def R (P : LP) (w t : ℝ) : ℝ := ev P.Q w (P.z t) / 2 ^ P.k
def R1 (P : LP) (w t : ℝ) : ℝ := ev (pmap rder P.Q) w (P.z t) / 2 ^ P.k * (P.q0 / P.th)
def R2 (P : LP) (w t : ℝ) : ℝ := ev (pmap rder (pmap rder P.Q)) w (P.z t) / 2 ^ P.k * (P.q0 / P.th) * (P.q0 / P.th)
/-- The ends. -/
def lo (P : LP) : ℝ := (P.tm - 2 * P.th) / P.q0
def hi (P : LP) : ℝ := (P.tm + 2 * P.th) / P.q0

end

section
variable {I : AI} {P : LP} {d m : ℕ}

theorem abs_z (h0 : 0 < P.th) (hq : 0 < P.q0) {t : ℝ} (ht : t ∈ Icc P.lo P.hi) : |P.z t| ≤ 2 := by
  have h0' : (0 : ℝ) < P.th := by exact_mod_cast h0
  have hq' : (0 : ℝ) < P.q0 := by exact_mod_cast hq
  have h1 := (div_le_iff₀ hq').1 ht.1
  have h2 := (le_div_iff₀ hq').1 ht.2
  rw [z, abs_div, abs_of_pos h0', div_le_iff₀ h0', abs_le]
  constructor <;> linarith only [h1, h2]

theorem hasDerivAt_z (P : LP) (t : ℝ) : HasDerivAt P.z (P.q0 / P.th) t := by
  have h := (((hasDerivAt_id t).const_mul (P.q0 : ℝ)).sub_const (P.tm : ℝ)).div_const (P.th : ℝ)
  exact h.congr_deriv (by simp)

theorem hasDerivAt_R (P : LP) (w t : ℝ) : HasDerivAt (P.R w) (P.R1 w t) t := by
  have h := ((hasDerivAt_ev w P.Q (P.z t)).comp t (P.hasDerivAt_z t)).div_const ((2 : ℝ) ^ P.k)
  exact h.congr_deriv (by simp only [R1]; ring)

theorem hasDerivAt_R1 (P : LP) (w t : ℝ) : HasDerivAt (P.R1 w) (P.R2 w t) t := by
  have h := (((hasDerivAt_ev w (pmap rder P.Q) (P.z t)).comp t (P.hasDerivAt_z t)).div_const ((2 : ℝ) ^ P.k)).mul_const ((P.q0 : ℝ) / P.th)
  exact h.congr_deriv (by simp only [R2]; ring)

theorem ev_S (P : LP) (w x : ℝ) : ev P.S w x = P.th * ev P.Q w x + (P.tm + P.th * x) * ev (pmap rder P.Q) w x := by
  simp only [S, ev_padd, ev_sc, ev_pz]; push_cast; ring

/-- `S = R + t·R'`. -/
theorem S_eq (h0 : 0 < P.th) (w t : ℝ) : P.R w t + t * P.R1 w t = ev P.S w (P.z t) / (P.th * 2 ^ P.k) := by
  have h0' : (0 : ℝ) < P.th := by exact_mod_cast h0
  have e : (P.tm + P.th * P.z t : ℝ) = P.q0 * t := by rw [z]; field_simp; ring
  rw [ev_S, e, R, R1]; field_simp

/-- `S'`, by differentiating the polynomial. -/
theorem S1_eq (h0 : 0 < P.th) (w t : ℝ) :
    2 * P.R1 w t + t * P.R2 w t = ev (pmap rder P.S) w (P.z t) / (P.th * 2 ^ P.k) * (P.q0 / P.th) := by
  have h1 := ((P.hasDerivAt_R w t).add ((hasDerivAt_id t).mul (P.hasDerivAt_R1 w t)))
  have h2 := (((hasDerivAt_ev w P.S (P.z t)).comp t (P.hasDerivAt_z t)).div_const ((P.th : ℝ) * 2 ^ P.k))
  have e : (fun t => P.R w t + t * P.R1 w t) = fun t => ev P.S w (P.z t) / (P.th * 2 ^ P.k) := funext fun t => S_eq h0 w t
  have h3 := h1.unique (e ▸ h2 : HasDerivAt (fun t => P.R w t + t * P.R1 w t) _ t)
  simp only [id, one_mul] at h3
  rw [show 2 * P.R1 w t + t * P.R2 w t = P.R1 w t + (P.R1 w t + t * P.R2 w t) by ring, h3]; ring

theorem length_rderN : ∀ (n : Int) (p : Row), (rderN n p).length = p.length
  | _, [] => rfl
  | n, a :: p => by simp [rderN, length_rderN (n + 1) p]

theorem length_rder : ∀ p : Row, (rder p).length ≤ p.length - 1
  | [] => le_rfl
  | a :: p => by simp [rder, length_rderN]

/-- The rows of a polynomial with the derivative taken. -/
theorem PB_rder {p : Poly} {n m B : ℕ} (h : PB n m B p) : PB n (m - 1) (pn (pmap rder p)) (pmap rder p) := by
  refine ⟨by rw [pmap_eq]; simpa using h.1, fun r hr => ?_, le_rfl⟩
  rw [pmap_eq, List.mem_map] at hr
  obtain ⟨s, hs, rfl⟩ := hr
  exact (length_rder s).trans (Nat.sub_le_sub_right (h.2.1 s hs) 1)

theorem PB_S {n B : ℕ} (hm : 2 ≤ m) (h : PB n m B P.Q) : PB n m (pn P.S) P.S := by
  have h1 := h.sc (P.th : Int)
  have h2 : ∀ r ∈ pz P.tm P.th (pmap rder P.Q), r.length ≤ m := fun r hr => by
    rw [pz, pmap_eq, List.mem_map] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    have := (PB_rder h).2.1 s hs
    simp only [length_radd, length_rsc, List.length_cons]; omega
  have h3 : PB n m (pn (pz P.tm P.th (pmap rder P.Q))) (pz P.tm P.th (pmap rder P.Q)) :=
    ⟨by rw [pz, pmap_eq, pmap_eq]; simpa using h.1, h2, le_rfl⟩
  have h4 := h1.add h3
  exact ⟨h4.1.trans (max_self n).le, fun r hr => (h4.2.1 r hr).trans (by omega), le_rfl⟩

theorem ev_num (I : AI) (P : LP) (w x : ℝ) : ev (P.num I) w x = P.q0 * 2 ^ P.k * ((I.am - I.q1 + I.ah * w) *
      (ev (pmap rder P.Q) w x * ev P.S w x) + I.q1 * (ev (pmap rder P.S) w x * ev P.Q w x)) -
    (I.am + I.q1 + I.ah * w) * (ev P.S w x * ev P.S w x * ev P.Q w x) := by
  simp only [num, ev_padd, ev_sc, ev_pt, ev_pprod]; push_cast; ring

theorem pack_num (I : AI) (P : LP) (X Y : Int) : pack X Y (P.num I) = numV I P X Y := by
  have h : ((pack X Y (P.num I) : Int) : ℝ) = (numV I P X Y : Int) := by
    rw [pack_cast, ev_num]; simp only [numV]; push_cast; simp only [pack_cast]
  exact_mod_cast h

theorem PB_num (h : P.Q.all (fun r => decide (r.length ≤ m)) = true) (hm : 2 ≤ m) : PB (3 * P.Q.length + 1) (3 * m) (P.numB I) (P.num I) := by
  have q := PB.self P.Q m h
  have q1 := PB_rder q
  have s := PB_S hm q
  have s1 := PB_rder s
  have t := (((q1.prod s).pt (I.am - I.q1 : Int) I.ah).add ((s1.prod q).sc (I.q1 : Int))).sc (P.q0 * 2 ^ P.k : ℕ)
  have u := (((s.prod s).prod q).pt (-(I.am + I.q1) : Int) (-I.ah))
  refine (t.add u).mono (by omega) (by omega) ?_
  simp only [numB, Int.natAbs_natCast]; exact le_rfl

/-- The digits have the value. -/
theorem ev_numU {b : ℕ} (h : P.Q.all (fun r => decide (r.length ≤ m)) = true) (hm : 2 ≤ m) (hB : P.numB I < 2 ^ b) (w x : ℝ) :
    ev (P.numU I b m) w x = ev (P.num I) w x := by
  have e1 : (2 : Int) * 2 ^ b = 2 ^ (b + 1) := by ring
  have e2 : (2 : Int) * 2 ^ ((b + 1) * (3 * m) - 1) = 2 ^ ((b + 1) * (3 * m)) := by
    rw [← pow_succ']; congr 1
    have : 0 < (b + 1) * (3 * m) := by positivity
    omega
  have k := ev_unpack (h := 2 ^ b) (H := 2 ^ ((b + 1) * (3 * m) - 1)) (m := 3 * m) (by positivity) (by rw [e1, e2, ← pow_mul]) w x
    (3 * P.Q.length + 1) (P.num I) ((PB_num (I := I) h hm).small (by exact_mod_cast hB))
  rw [e1, e2, pack_num] at k
  exact k

theorem of_ok (h : P.ok I d m = true) : 0 < P.th ∧ 2 * P.th ≤ P.tm ∧ 0 < P.q0 ∧ 0 < I.q1 ∧ 0 < plow (pE P.Q) ∧ 0 < plow (pE P.S) ∧
    ∃ M : ℕ, (∀ w x : ℝ, |w| ≤ 2 → |x| ≤ 2 → |ev (P.num I) w x| ≤ M) ∧
    (2 ^ d * M : ℤ) ≤ P.th * 2 ^ P.k * I.q1 * plow (pE P.Q) * plow (pE P.S) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ⟨m0, g1⟩, g2⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, _, fun w x hw hx => by rw [← ev_numU g1 m0 g2]; exact abs_ev_le hw hx _, h7⟩

private theorem combine {A B q0 K q1 th r r1 s s1 : ℝ} (hr : 0 < r) (hs : 0 < s) (hK : 0 < K) (hq : 0 < q1) (ht : 0 < th) :
    (A / q1) * (r1 / K * (q0 / th) / (r / K)) - (B / q1) * (s / (th * K)) + s1 / (th * K) * (q0 / th) / (s / (th * K)) =
      (q0 * K * (A * (r1 * s) + q1 * (s1 * r)) - B * (s * s * r)) / (th * K * q1 * r * s) := by
  field_simp; ring

/-- The step of `Near` from the check. -/
theorem near (h : P.ok I d m = true) {a w : ℝ} (ha : 0 < a) (hw : |w| ≤ 2) (e : a = (I.am + I.ah * w) / I.q1) (hd : (1 / 2 ^ d : ℝ) * P.hi ≤ 1 / 100)
    (H : Near (1 / 2 ^ d) a P.lo (P.R w P.lo) (P.R w P.lo + P.lo * P.R1 w P.lo)) {t : ℝ} (ht : t ∈ Icc P.lo P.hi) :
    Near (1 / 2 ^ d) a t (P.R w t) (P.R w t + t * P.R1 w t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, M, hM, h7⟩ := of_ok h
  have th0 : (0 : ℝ) < P.th := by exact_mod_cast h1
  have q00 : (0 : ℝ) < P.q0 := by exact_mod_cast h3
  have q10 : (0 : ℝ) < I.q1 := by exact_mod_cast h4
  have K0 : (0 : ℝ) < 2 ^ P.k := by positivity
  have hr : ∀ t ∈ Icc P.lo P.hi, (plow (pE P.Q) : ℝ) ≤ ev P.Q w (P.z t) := fun t ht => plow_le hw (abs_z h1 h3 ht) _
  have hs : ∀ t ∈ Icc P.lo P.hi, (plow (pE P.S) : ℝ) ≤ ev P.S w (P.z t) := fun t ht => plow_le hw (abs_z h1 h3 ht) _
  have r0 : (0 : ℝ) < plow (pE P.Q) := by exact_mod_cast h5
  have s0 : (0 : ℝ) < plow (pE P.S) := by exact_mod_cast h6
  refine Near.step (R := P.R w) (R' := P.R1 w) (R'' := P.R2 w) ha ?_ hd (by positivity) (fun t _ => P.hasDerivAt_R w t)
    (fun t _ => P.hasDerivAt_R1 w t) (fun t ht => div_pos (r0.trans_le (hr t ht)) K0) (fun t ht => ?_) (fun t ht => ?_) H ht
  · have : (2 * P.th : ℝ) ≤ P.tm := by exact_mod_cast h2
    exact div_nonneg (by linarith only [this]) q00.le
  · rw [S_eq h1]; exact div_pos (s0.trans_le (hs t ht)) (by positivity)
  · have a1 : a - 1 = (I.am - I.q1 + I.ah * w) / I.q1 := by rw [e]; field_simp; ring
    have a2 : a + 1 = (I.am + I.q1 + I.ah * w) / I.q1 := by rw [e]; field_simp; ring
    have r1 := r0.trans_le (hr t ht)
    have s1 := s0.trans_le (hs t ht)
    rw [S_eq h1, S1_eq h1, a1, a2, R, R1, combine r1 s1 K0 q10 th0, ← ev_num, abs_div, abs_of_pos (by positivity : (0 : ℝ) <
      P.th * 2 ^ P.k * I.q1 * ev P.Q w (P.z t) * ev P.S w (P.z t)), div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have k1 := hM w (P.z t) hw (abs_z h1 h3 ht)
    have k2 : (2 ^ d * M : ℝ) ≤ P.th * 2 ^ P.k * I.q1 * plow (pE P.Q) * plow (pE P.S) := by exact_mod_cast h7
    have k3 : (P.th * 2 ^ P.k * I.q1 * plow (pE P.Q) * plow (pE P.S) : ℝ) ≤ P.th * 2 ^ P.k * I.q1 * ev P.Q w (P.z t) * ev P.S w (P.z t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hr t ht) (by positivity)) (hs t ht) s0.le (by positivity)
    have k4 := mul_le_mul_of_nonneg_right k1 (by positivity : (0 : ℝ) ≤ 2 ^ d)
    linarith only [k2, k3, k4]

end

end LP

end Mathri.Special.GammaIncInv
