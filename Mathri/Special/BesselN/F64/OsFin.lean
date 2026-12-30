/-
**The oscillating region**: the value `oscV` of `oscE` keeps the promise of `jn` and `yn` (`oscV_ok`).
-/
module

public import Mathri.Special.BesselN.F64.OsVal
public import Mathri.Special.BesselN.F64.OscGeo
public import Mathri.Special.BesselN.Order
public import Mathri.Promise.Cond
import Mathri.Special.BesselN.F64.Osc
import Mathri.Special.BesselN.F64.OscPhase
import Mathri.Special.BesselN.F64.OsCs
import Mathri.Special.BesselN.F64.OsSum
import Mathri.Special.BesselN.F64.OsNrm
import Mathri.Special.BesselN.F64.OsEnd
import Mathri.Special.BesselN.F64.Rnd
import Mathri.Special.BesselN.F64.Border
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats Mathri.Special.BesselJ Mathri.NoFma

/-- The numbers of the region. -/
private structure Geo (n : ℕ) (x r : ℝ) : Prop where
  xn : (n : ℝ) ^ 2 < x ^ 2
  reg : Osc.Reg n x
  hu : uN (n ^ 2) x = 1 / r
  hg : gN (n ^ 2) x = (n : ℝ) ^ 2 / r ^ 3
  sq : √(x ^ 2 - (n : ℝ) ^ 2) = r
  r1 : 228 / 10 ≤ r
  g41 : 41 * (n : ℝ) ^ 2 ≤ r ^ 3
  X1 : 1 + (n : ℝ) ^ 2 / r ^ 2 ≤ 68 / 1000 * r
  U1 : 1 / r ≤ 4369 / 10 ^ 5
  G1 : (n : ℝ) ^ 2 / r ^ 3 ≤ 2401 / 10 ^ 5

private theorem geo {n : ℕ} {x r : ℝ} (r0 : 0 < r) (hr : r ^ 2 = x ^ 2 - (n : ℝ) ^ 2) (h1 : 524 < r ^ 2) (h2 : (n : ℝ) ^ 4 * 1736 < r ^ 6) : Geo n x r := by
  obtain ⟨xn, reg⟩ := _root_.Mathri.Special.BesselN.F64.Border.above (n := n) (x := x) (by rw [← hr]; exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)) (by rw [← hr, ← pow_mul]; exact h2)
  have sq : √(x ^ 2 - (n : ℝ) ^ 2) = r := by rw [← hr, Real.sqrt_sq r0.le]
  have hu : uN (n ^ 2) x = 1 / r := by rw [uN, sq]
  have hg : gN (n ^ 2) x = (n : ℝ) ^ 2 / r ^ 3 := by rw [gN, hu]; field_simp
  refine ⟨xn, reg, hu, hg, sq, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) r0.le (by norm_num; linarith only [h1])
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have := pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4
    rw [mul_pow, ← pow_mul, ← pow_mul]; norm_num; linarith only [h2, this]
  · have a := reg.1
    have b := reg.2
    rw [hu, div_le_iff₀ r0] at a
    rw [hg, div_le_iff₀ (by positivity)] at b
    have : (n : ℝ) ^ 2 / r ^ 2 ≤ 241 / 10000 * r := by rw [div_le_iff₀ (by positivity)]; linarith only [b]
    linarith only [a, this]
  · rw [div_le_iff₀ r0]
    have : 22889 / 1000 ≤ r := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) r0.le (by norm_num; linarith only [h1])
    norm_num; linarith only [this]
  · rw [div_le_iff₀ (by positivity)]
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have := pow_pos r0 6
    rw [mul_pow, ← pow_mul, ← pow_mul]; norm_num; linarith only [h2, this]

/-- The amplitude. -/
private theorem amp {r : ℝ} (r0 : 0 < r) : √(2 / Real.pi) * √(1 / r) = √(2 / (Real.pi * r)) ∧ √(1 / r) * √(1 / r) = 1 / r ∧ 0 < √(1 / r) ∧ 0 < √(2 / Real.pi) := by
  have := Real.pi_pos
  exact ⟨by rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp, Real.mul_self_sqrt (by positivity), Real.sqrt_pos.2 (by positivity), Real.sqrt_pos.2 (by positivity)⟩

private theorem end_ (b : Bool) {n : ℕ} {m x : Binary64} {r : ℝ} (h : OIn m x r) (h1 : 524 < r ^ 2) (h2 : (n : ℝ) ^ 4 * 1736 < r ^ 6) (vm : val m = n) {off : BitVec 32} {δ V D' : ℝ}
    (ho : (off.toNat : ℝ) * (Real.pi / 128) = 2 * Real.pi + δ)
    (hv : |√(2 / Real.pi) * yO n δ Cert.Osc.pO Cert.Osc.qO (val x) - V| ≤ 1 / 2 ^ 64 * √(2 / Real.pi * uN (n ^ 2) (val x)))
    (hd : |√(2 / Real.pi) * dO n δ Cert.Osc.pO Cert.Osc.qO (val x) - D'| * √(uN (n ^ 2) (val x)) ≤ 1 / 2 ^ 64 * √(2 / Real.pi)) :
    F64.CondClose (osY b (osA b (oR b m x) x) (osW b (osIx (oX b m x).2 (nfPHR (oX b m x).1) off (BitVec.ofNat 32 n) (OFar m x))
      (osF b (oX b m x).2 (nfPHR (oX b m x).1).2.1 (nfPHR (oX b m x).1).2.2) (osP b (oU b m x) (oG b m x)) (osQ b (oU b m x) (oG b m x)))) V |D'| 0 := by
  have r0 := h.r0
  have G := geo (n := n) (x := val x) r0 (by rw [h.hr, vm]) h1 h2
  obtain ⟨x1, x2, x3, x4, -, A', xe, A1, A2, A3⟩ := h.oX_ok b (by rw [vm]; exact G.g41)
  obtain ⟨K, k1, f1, f2, f3, f4, f5⟩ := osF_ok b x1 x2 x3 x4
  have ix := osIx_ok (off := off) (n := n) (far := OFar m x) k1
  set F := osF b (oX b m x).2 (nfPHR (oX b m x).1).2.1 (nfPHR (oX b m x).1).2.2
  have ent := osT_ok ix
  have U0 : 0 ≤ 1 / r := by positivity
  have G0 : 0 ≤ (n : ℝ) ^ 2 / r ^ 3 := by positivity
  have U1 : 1 / r ≤ 437 / 10000 := by rw [← G.hu]; exact G.reg.1
  have G1 : (n : ℝ) ^ 2 / r ^ 3 ≤ 241 / 10000 := by rw [← G.hg]; exact G.reg.2
  obtain ⟨n1, n2, n3, n4⟩ := os_nrm U0 U1 G0 G1
  obtain ⟨fu, eu, -⟩ := h.u_ok b
  obtain ⟨fg, eg⟩ := h.g_ok b
  rw [vm] at eg
  obtain ⟨⟨p1, p2⟩, q1, q2⟩ := osPQ_ok b fu fg U0 G0 eu eg G.U1 G.G1
  have pf := osP_far b fu fg U0 G0 eu eg
  set u := 1 / r with hu
  set g := (n : ℝ) ^ 2 / r ^ 3 with hg
  set Ph := osP b (oU b m x) (oG b m x)
  set Qh := osQ b (oU b m x) (oG b m x)
  have sP : |val Ph| ≤ 91 / 10 ^ 5 := by
    have := abs_add_le (1 + val Ph - pe 0 Cert.Osc.pO u g) (pe 0 Cert.Osc.pO u g - 1)
    rw [show 1 + val Ph - pe 0 Cert.Osc.pO u g + (pe 0 Cert.Osc.pO u g - 1) = val Ph by ring] at this
    exact this.trans ((add_le_add p2 n1).trans (by norm_num))
  have sQ : |val Qh| ≤ 113 / 10 ^ 4 := by
    have := abs_add_le (val Qh - pe 0 Cert.Osc.qO u g) (pe 0 Cert.Osc.qO u g)
    rw [sub_add_cancel] at this
    exact this.trans ((add_le_add q2 n2).trans (by norm_num))
  obtain ⟨w1, w2, w3, w4, w5⟩ := osW_ok b ent f1 f2 f3 f4 p1 sP q1 sQ
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := osA_ok b h
  obtain ⟨y1, z, y2, y3⟩ := osY_ok b a1 a2 w1 w2 a6 a7 a3 a4 a5 w3 w4
  obtain ⟨s1, s2, s3, s4⟩ := amp r0
  have A0 : 0 < √(2 / (Real.pi * r)) := by rw [← s1]; exact mul_pos s4 s3
  rw [Real.sqrt_mul (by positivity), G.hu, s1] at hv
  rw [G.hu] at hd
  set A := √(2 / (Real.pi * r)) with hA
  set P := pe 0 Cert.Osc.pO u g
  set Q := pe 0 Cert.Osc.qO u g
  set θ := thN n δ (val x) with hθ
  set ψ := ((K + off.toNat - if OFar m x then 64 * (n : ℤ) else 0 : ℤ) : ℝ) * Real.pi / 128 + (val F.1 + val F.2) with hψ
  -- the phase
  have hd' : |ψ - 2 * Real.pi - θ| ≤ (A' + 1 / 100) / 2 ^ 53 := by
    have e : ψ - 2 * Real.pi - θ = (val F.1 + val F.2 - (val (oX b m x).1 + val (oX b m x).2 - K * (Real.pi / 128))) +
        (val (oX b m x).1 + val (oX b m x).2 - (r - val m * Real.arccos (val m / val x) + if OFar m x then val m * (Real.pi / 2) else 0)) := by
      rw [hψ, hθ, thN, G.sq, vm]
      split_ifs <;> push_cast <;> linear_combination ho
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add f5 xe).trans ?_)
    norm_num; linarith only
  have c1 : Real.cos ψ = Real.cos (θ + (ψ - 2 * Real.pi - θ)) := by rw [show θ + (ψ - 2 * Real.pi - θ) = ψ - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  have c2 : Real.sin ψ = Real.sin (θ + (ψ - 2 * Real.pi - θ)) := by rw [show θ + (ψ - 2 * Real.pi - θ) = ψ - 2 * Real.pi by ring, Real.sin_sub_two_pi]
  rw [c1, c2] at w5
  -- the units
  have hz : |z / A - ((1 + val Ph) * Real.cos (θ + (ψ - 2 * Real.pi - θ)) - val Qh * Real.sin (θ + (ψ - 2 * Real.pi - θ)))| ≤ 487 / 10000 / 2 ^ 53 + 1 / 2 ^ 80 := by
    have : |z / A - (val (osW b (osIx (oX b m x).2 (nfPHR (oX b m x).1) off (BitVec.ofNat 32 n) (OFar m x)) F Ph Qh).1 +
        val (osW b (osIx (oX b m x).2 (nfPHR (oX b m x).1) off (BitVec.ofNat 32 n) (OFar m x)) F Ph Qh).2)| ≤ 1 / 2 ^ 80 := by
      rw [div_sub' A0.ne', abs_div, abs_of_pos A0, div_le_iff₀ A0]
      exact y3.trans (le_of_eq (by ring))
    exact (abs_sub_le _ _ _).trans ((add_le_add this w5).trans (le_of_eq (add_comm _ _)))
  have hw : |P * Real.cos θ - Q * Real.sin θ - V / A| ≤ 1 / 2 ^ 64 := by
    rw [sub_div' A0.ne', abs_div, abs_of_pos A0, div_le_iff₀ A0]
    refine le_trans (le_of_eq ?_) hv
    rw [yO, G.hu, G.hg, ← mul_assoc, s1, mul_comm]
  have hD : |-(1 + (n : ℝ) ^ 2 / r ^ 2) * ((P / 2 + pe 1 Cert.Osc.pO u g) * Real.cos θ - (Q / 2 + pe 1 Cert.Osc.qO u g) * Real.sin θ) - r * (P * Real.sin θ + Q * Real.cos θ) - D' / A| ≤ r / 2 ^ 64 := by
    rw [sub_div' A0.ne', abs_div, abs_of_pos A0, div_le_iff₀ A0]
    have e1 : (u + g) / u = 1 + (n : ℝ) ^ 2 / r ^ 2 := by rw [hu, hg]; field_simp
    have e2 : 1 / u = r := by rw [hu, one_div_one_div]
    rw [dO, dF, G.hu, G.hg, e1, e2, ← mul_assoc, s1] at hd
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (hd.trans (le_of_eq ?_))) s3
    · congr 2; ring
    · rw [← s1]
      have : r * (√u * √u) = 1 := by rw [s2]; field_simp
      linear_combination -(1 / 2 ^ 64 * √(2 / Real.pi)) * this
  have X1 := G.X1
  have r1 := G.r1
  have N0 : 0 ≤ (n : ℝ) ^ 2 / r ^ 2 := by positivity
  have n31 : (n : ℝ) ^ 2 ≤ 2 ^ 62 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg n) (vm ▸ h.n31) 2
    exact this.trans (by norm_num)
  have big : ∀ k : ℕ, 2 ^ k ≤ r → (n : ℝ) ^ 2 / r ^ 2 ≤ 2 ^ 62 / 2 ^ (k * 2) := fun k hk =>
    div_le_div₀ (by positivity) n31 (by positivity) (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hk 2)
  have pp : 0 ≤ A' + 1 / 100 := by
    have := (abs_nonneg _).trans xe
    have := mul_nonneg this (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
    norm_num at this; linarith only [this]
  have A2' : A' * (1 + (n : ℝ) ^ 2 / r ^ 2) ≤ 35 / 1000 * r := by
    rw [vm, ← mul_div_assoc, le_div_iff₀ (by positivity)] at A2; exact A2
  have E := os_end n1 n2 n3 n4 hd' pp (by linarith only [A3]) (eP := if r ≤ 2 ^ 26 then 162 / 1000 else 4 / 100) (r := r) (X := 1 + (n : ℝ) ^ 2 / r ^ 2) (by
      split_ifs with c
      · exact p2
      · have c' := (not_le.1 c).le
        refine pf ?_ ?_
        · rw [hu]; exact (one_div_le_one_div_of_le (by positivity) c').trans (by norm_num)
        · rw [hg]
          exact (div_le_div₀ (by positivity) n31 (by positivity) (pow_le_pow_left₀ (by positivity) c' 3)).trans (by norm_num))
    q2 hz hw hD r1 (by linarith only [N0]) (by linarith only [A1, r1]) (by linarith only [A2', X1, r1]) (fun k => by
      have := big 54 k; norm_num at this; linarith only [this]) (by
      split_ifs with c
      · exact .inl ⟨le_rfl, c, X1⟩
      · have c' := (not_le.1 c).le
        refine .inr ⟨le_rfl, ?_⟩
        have := big 26 c'
        norm_num at this c'; linarith only [this, c'])
  refine .inl ⟨y1, ?_⟩
  rw [y2, zpow_zero, one_mul, show (2 : ℝ) ^ (-53 : ℤ) * |D'| = |D'| / 2 ^ 53 by rw [zpow_neg]; norm_num; ring]
  refine rnd_lim ?_ (by positivity)
  have k1 := mul_le_mul_of_nonneg_left E A0.le
  have e1 : A * |z / A - V / A| = |z - V| := by rw [← sub_div, abs_div, abs_of_pos A0]; field_simp
  have R : A * (max ((|V / A| + |D' / A|) / 2) |D' / A| / 2 ^ 53) ≤ rlim V (|D'| / 2 ^ 53) := by
    rw [rlim, abs_div, abs_div, abs_of_pos A0]
    rcases max_cases ((|V| / A + |D'| / A) / 2) (|D'| / A) with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]; exact le_trans (le_of_eq (by field_simp)) (le_max_left _ _)
    · rw [e]; exact le_trans (le_of_eq (by field_simp)) (le_max_right _ _)
  have R0 : 0 ≤ rlim V (|D'| / 2 ^ 53) := le_trans (by positivity) (le_max_right _ _)
  rw [e1] at k1
  refine k1.trans ?_
  rw [mul_div_assoc, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left R (by norm_num)).trans (mul_le_mul_of_nonneg_right (by norm_num) R0)

/-- **The oscillating region.** -/
theorem oscV_ok {n : ℕ} {m x : Binary64} {r : ℝ} (h : OIn m x r) (h1 : 524 < r ^ 2) (h2 : (n : ℝ) ^ 4 * 1736 < r ^ 6) (vm : val m = n) (b y : Bool) :
    F64.CondClose (oscV b y m x (BitVec.ofNat 32 n)) ((if y then yR else jR) n (val x)) |val x * deriv ((if y then yR else jR) n) (val x)| 0 := by
  have G := geo (n := n) (x := val x) h.r0 (by rw [h.hr, vm]) h1 h2
  have n2 : 2 ≤ n := by exact_mod_cast vm ▸ h.n2
  cases y
  · have a := Osc.osc_j n2 h.x0 G.xn G.reg
    have d := Osc.osc_dj n2 h.x0 G.xn G.reg
    rw [sN_jR _ h.x0] at a
    rw [dN_jR _ h.x0, ← deriv_jR n h.x0.ne'] at d
    exact end_ b h h1 h2 vm (off := 224#32) (by rw [show (224#32).toNat = 224 from rfl]; push_cast; ring) a d
  · have a := Osc.osc_y n2 h.x0 G.xn G.reg
    have d := Osc.osc_dy n2 h.x0 G.xn G.reg
    rw [sN_yR _ h.x0] at a
    rw [dN_yR _ h.x0, ← deriv_yR n h.x0] at d
    exact end_ b h h1 h2 vm (off := 160#32) (by rw [show (160#32).toNat = 160 from rfl]; push_cast; ring) a d

end Mathri.Special.BesselN.F64
