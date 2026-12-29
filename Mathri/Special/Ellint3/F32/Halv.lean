/-
The halvings of `ellint_3f` in binary64: `x`, `y`, `z` as in `Mathri.Special.Ellint1.F32.Step`, `p = z - Nσ` beside them, and the sum of
the terms `2^j·R(e_j)/d_j` (`lpP`, `lpP_spec`).
-/
module

public import Mathri.Special.Ellint3.F32.Step
public import Mathri.Special.Ellint2.F32.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats
open Mathri.Special.Ellint2.F32 (pw pw_ap one_le_zs)

/-- `x`, `y`, `z`, `p` and the sum. -/
structure St5 where
  x : Binary64
  y : Binary64
  z : Binary64
  p : Binary64
  S : Binary64

/-- `n` halvings from the `i`th. -/
def lpP (R : Binary64 → Binary64 → Binary64) (Ks : Binary64) : ℕ → ℕ → St5 → St5
  | 0, _, s => s
  | n + 1, i, s =>
    let X := ExecFloat.Binary.sqrt s.x
    let Y := ExecFloat.Binary.sqrt s.y
    let Z := ExecFloat.Binary.sqrt s.z
    let P := ExecFloat.Binary.sqrt s.p
    let p' := nxP X Y Z s.p
    let r := stp s.x s.y s.z
    lpP R Ks n (i + 1) ⟨r.2.1, r.2.2.1, r.2.2.2, p', s.S + d64 (pw i) * trm R Ks X Y Z P p'⟩

/-- `n + 1` halvings from `z = 1`. -/
def halvP (R : Binary64 → Binary64 → Binary64) (Ks : Binary64) (n : ℕ) (c D p : Binary64) : St5 :=
  let o := d64 0x3ff0000000000000
  let f := fst c D
  let p' := nxP c D o p
  lpP R Ks n 1 ⟨f.1, f.2.1, f.2.2, p', trm R Ks c D o (ExecFloat.Binary.sqrt p) p'⟩

variable {N m σ : ℝ} {R : Binary64 → Binary64 → Binary64} {Ks : Binary64}

/-- What the terms add up to. -/
noncomputable def sumR (N m σ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => sumR N m σ n + 2 ^ n * (1 / dZ N m σ (zs m σ n) * rcI (eZ N m σ (zs m σ n)))

theorem sumX_eq (h : StZ m σ 1) (hN : N < 1) : ∀ n, sumX N m σ n = σ * √σ * sumR N m σ n
  | 0 => by simp [sumX, sumR]
  | n + 1 => by
    simp only [sumX, sumR]
    rw [sumX_eq h hN n, term_eq (zs_st h n) hN]; ring

theorem zs_le4 (h : StZ m σ 1) : ∀ n, zs m σ n ≤ 4 ^ n
  | 0 => by simp [zs]
  | n + 1 => by
    have a := zs_le4 h n
    have st := zs_st h n
    refine le_trans ?_ (show 4 * zs m σ n ≤ 4 ^ (n + 1) by rw [pow_succ]; linarith only [a])
    show nextZ m σ (zs m σ n) ≤ _
    obtain ⟨-, -, e⟩ := next_eq st
    have r1 : √(zs m σ n - σ) ≤ √(zs m σ n) := Real.sqrt_le_sqrt (by linarith only [st.s0])
    have r2 : √(zs m σ n - m * σ) ≤ √(zs m σ n) := Real.sqrt_le_sqrt (by linarith only [mul_nonneg st.m0 st.s0])
    have z := Real.mul_self_sqrt st.z0.le
    have q := mul_le_mul (add_le_add_left r1 (√(zs m σ n))) (add_le_add_left r2 (√(zs m σ n)))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [e]
    linarith only [q, z]

private theorem zs_big (h : StZ m σ 1) {n : ℕ} (hn : n ≤ 6) : zs m σ n ≤ 2 ^ 50 :=
  (zs_le4 h n).trans ((pow_le_pow_right₀ (by norm_num) hn).trans (by norm_num))

/-- What the state approximates. -/
structure StOK (N m σ : ℝ) (i : ℕ) (k ks : ℝ) (j ns : ℕ) (s : St5) : Prop where
  tri : Tri m σ (zs m σ i) k j s.x s.y s.z
  hp : Ap k 140 s.p (zs m σ i - N * σ)
  hS : Ap ks ns s.S (sumR N m σ i)

theorem Tri_mono {ζ k k' : ℝ} {j : ℕ} {x y z : Binary64} (h : Tri m σ ζ k j x y z) (hk : k ≤ k') : Tri m σ ζ k' j x y z :=
  ⟨h.st, h.hx.mono hk le_rfl, h.hy.mono hk le_rfl, h.hz.mono hk le_rfl⟩

theorem lpP_spec (h1 : StZ m σ 1) (hN : N < 1) (N1 : -1 ≤ N) (hK : KsOK Ks N m σ) (hR : ∀ i, RcOK R (eZ N m σ (zs m σ i))) :
    ∀ (n i : ℕ) {k ks : ℝ} {j ns : ℕ} {s : St5}, StOK N m σ i k ks j ns s → 0 ≤ k → k + 9 * n ≤ 8300 → 540002 ≤ ks → ks + n ≤ 2 ^ 20 →
      i + n ≤ 6 → j + n ≤ 70 → 285 ≤ ns → ns + n ≤ 400 → StOK N m σ (i + n) (k + 9 * n) (ks + n) (j + n) (ns + n) (lpP R Ks n i s)
  | 0, i, k, ks, j, ns, s, h, _, _, _, _, _, _, _, _ => by simpa [lpP] using h
  | n + 1, i, k, ks, j, ns, s, h, h0, hk, hs, hs', hi, hj, hn, hn' => by
    push_cast at hk hs'
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have k9 : k ≤ 8300 := by linarith only [hk, n0]
    have kb : k ≤ 2 ^ 20 := k9.trans (by norm_num)
    have T := (stp_spec h.tri h0 (k9.trans (by norm_num)) (by omega)).2
    have rx := (h.tri.hx.sqrt kb (by omega)).mono le_rfl (by omega : j ≤ 70)
    have ry := (h.tri.hy.sqrt kb (by omega)).mono le_rfl (by omega : j ≤ 70)
    have rz := (h.tri.hz.sqrt kb (by omega)).mono le_rfl (by omega : j ≤ 70)
    have rp := (h.hp.mono le_rfl (by norm_num : 140 ≤ 2 * 70)).sqrt kb (by norm_num)
    have st := zs_st h1 i
    have p' := nxP_spec st hN N1 ((zs_big h1 (n := i + 1) (by omega)).trans (by norm_num)) h0 k9 rx ry rz h.hp
    have t := trm_spec st hN N1 (one_le_zs h1 i) (zs_big h1 (by omega)) h0 k9 rx ry rz rp p' hK (hR i)
    have t2 := (pw_ap (i := i) (by omega)).mul t le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have a := h.hS.add (t2.mono (k' := ks) (n' := ns) (by linarith only [hs]) (by omega)) (by linarith only [hs', n0]) (by omega)
    have := lpP_spec h1 hN N1 hK hR n (i + 1) (s := ⟨_, _, _, _, _⟩) ⟨Tri_mono T (by linarith only [] : k + 8 ≤ k + 9), p', a⟩ (by linarith only [h0])
      (by linarith only [hk]) (by linarith only [hs]) (by linarith only [hs']) (by omega) (by omega) (by omega) (by omega)
    rw [show i + (n + 1) = i + 1 + n by omega, show k + 9 * ((n + 1 : ℕ) : ℝ) = k + 9 + 9 * n by push_cast; ring,
      show ks + ((n + 1 : ℕ) : ℝ) = ks + 1 + n by push_cast; ring, show j + (n + 1) = j + 1 + n by omega, show ns + (n + 1) = ns + 1 + n by omega]
    exact this

/-- **The halvings from the start.** -/
theorem halvP_spec (h1 : StZ m σ 1) (hN : N < 1) (N1 : -1 ≤ N) (hK : KsOK Ks N m σ) (hR : ∀ i, RcOK R (eZ N m σ (zs m σ i)))
    {c D p : Binary64} (hc : Ap 1024 64 c √(1 - σ)) (hD : Ap 4098 64 D √(1 - m * σ)) (hp : Ap 8192 140 p (1 - N * σ)) {n : ℕ} (hn : n ≤ 5) :
    StOK N m σ (n + 1) (8201 + 9 * n) (540002 + n) (65 + n) (285 + n) (halvP R Ks n c D p) := by
  have f := fst_spec h1 (k := 4098) (j := 63) (hc.mono (by norm_num) le_rfl) hD (by norm_num) (by norm_num) (by norm_num)
  have o : Ap (8192 / 2 + 2) 70 (d64 0x3ff0000000000000) √1 := by rw [Real.sqrt_one]; exact one_ap (by norm_num) 70
  have hc' : Ap (8192 / 2 + 2) 70 c √(1 - σ) := hc.mono (by norm_num) (by norm_num)
  have hD' : Ap (8192 / 2 + 2) 70 D √(1 - m * σ) := hD.mono (by norm_num) (by norm_num)
  have rp := (hp.mono le_rfl (by norm_num : 140 ≤ 2 * 70)).sqrt (by norm_num) (by norm_num)
  have p' := nxP_spec h1 hN N1 ((zs_big h1 (n := 1) (by omega)).trans (by norm_num)) (by norm_num) (by norm_num) hc' hD' o hp
  have t := trm_spec h1 hN N1 le_rfl (by norm_num) (by norm_num) (by norm_num) hc' hD' o rp p' hK (hR 0)
  have e : sumR N m σ 1 = 1 / dZ N m σ 1 * rcI (eZ N m σ 1) := by simp [sumR, zs]
  rw [← e] at t
  have n5 : (n : ℝ) ≤ 5 := by exact_mod_cast hn
  have := lpP_spec h1 hN N1 hK hR n 1 (s := ⟨_, _, _, _, _⟩) (k := 8201) (ks := 540002) (j := 65) (ns := 285)
    ⟨Tri_mono f (by norm_num), p'.mono (by norm_num) le_rfl, t.mono (by norm_num) (by norm_num)⟩ (by norm_num) (by linarith only [n5]) le_rfl
    (by norm_num; linarith only [n5]) (by omega) (by omega) le_rfl (by omega)
  rw [show 1 + n = n + 1 by omega] at this
  exact this

end Mathri.Special.Ellint3.F32
