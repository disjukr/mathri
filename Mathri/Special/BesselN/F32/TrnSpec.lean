/-
**The transition region of the binary32 `J_n` and `Y_n`** (`trnJ_spec`, `trnY_spec`): for every `n` from 16 to `2^32 - 1` and every binary32
`x > 0` that passes neither `tstF` nor `tstE`, the binary64 value `trnF` is within `9e-9·(|f| + 2·|D|)` of `f = J_n(x)` or `Y_n(x)`,
`D = x·f'(x)`, with FMA or without.
-/
module

public import Mathri.Special.BesselN.F32.TrnFn
public import Mathri.Special.BesselN.F32.TrnTst
public import Mathri.Special.BesselN.Edge
import Mathri.Special.BesselN.F32.TrnCert
import Mathri.Special.BesselN.F32.TrnRoot
import Mathri.Special.BesselN.F32.TrnEval
import Mathri.Special.BesselN.F32.TrnArg
import Mathri.Special.BesselN.F32.TrnOde
import Mathri.Special.BesselN.TransRelJ
import Mathri.Special.BesselN.TransRelY

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselJ Mathri.Special.BesselI.F32 FloatLib.Floats
open Mathri.Tgamma (wMagic)

set_option exponentiation.threshold 2000

/-- `q = n^(-2/3)`. -/
private theorem q_ex {n : ℕ} (h1 : 16 ≤ n) (h2 : n < 2 ^ 32) :
    ∃ q : ℝ, 0 < q ∧ q ^ 3 * (n : ℝ) ^ 2 = 1 ∧ q ≤ 197 / 1250 ∧ 1 / 2700000 ≤ q := by
  have n1 : (16 : ℝ) ≤ n := by exact_mod_cast h1
  have n2 : (n : ℝ) ≤ 2 ^ 32 := by exact_mod_cast h2.le
  have n0 : 0 < (n : ℝ) ^ 2 := by positivity
  have e : ((1 / (n : ℝ) ^ 2) ^ (((3 : ℕ) : ℝ)⁻¹)) ^ 3 = 1 / (n : ℝ) ^ 2 := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have q0 : 0 < (1 / (n : ℝ) ^ 2) ^ (((3 : ℕ) : ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
  generalize (1 / (n : ℝ) ^ 2) ^ (((3 : ℕ) : ℝ)⁻¹) = q at *
  have a := pow_le_pow_left₀ (by norm_num) n1 2
  have b := pow_le_pow_left₀ (by positivity) n2 2
  refine ⟨q, q0, by rw [e]; field_simp, le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_,
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) q0.le ?_⟩
  · rw [e, div_le_iff₀ n0]; norm_num at a ⊢; linarith only [a]
  · rw [e, le_div_iff₀ n0]; norm_num at b ⊢; linarith only [b]

private theorem wAB (y : Bool) : (Fin64 (f64w (if y then 0x3ff1c71c71c71c72 else 0x3fe1c71c71c71c72)) ∧
    |val (f64w (if y then 0x3ff1c71c71c71c72 else 0x3fe1c71c71c71c72)) - cA y| ≤ 1 / 10 ^ 15) ∧
    Fin64 (f64w (if y then 0x4002872b020c49ba else 0x3fed0e5604189375)) ∧
    |val (f64w (if y then 0x4002872b020c49ba else 0x3fed0e5604189375)) - cB y| ≤ 1 / 10 ^ 15 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff1c71c71c71c72) (q := 0x11c71c71c71c72 / 2 ^ 52) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x3fe1c71c71c71c72) (q := 0x11c71c71c71c72 / 2 ^ 53) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0x4002872b020c49ba) (q := 0x12872b020c49ba / 2 ^ 51) (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := 0x3fed0e5604189375) (q := 0x1d0e5604189375 / 2 ^ 53) (by decide +kernel)
  cases y
  · refine ⟨⟨f2, ?_⟩, f4, ?_⟩
    · change |val (f64w 0x3fe1c71c71c71c72) - 5 / 9| ≤ _
      rw [f64w, v2, abs_le]; constructor <;> norm_num
    · change |val (f64w 0x3fed0e5604189375) - 227 / 250| ≤ _
      rw [f64w, v4, abs_le]; constructor <;> norm_num
  · refine ⟨⟨f1, ?_⟩, f3, ?_⟩
    · change |val (f64w 0x3ff1c71c71c71c72) - 10 / 9| ≤ _
      rw [f64w, v1, abs_le]; constructor <;> norm_num
    · change |val (f64w 0x4002872b020c49ba) - 579 / 250| ≤ _
      rw [f64w, v3, abs_le]; constructor <;> norm_num

/-- The numbers of a cell. -/
private theorem nums (y : Bool) {S : ℝ} (s0 : -(252 / 100) ≤ S) (s1 : S ≤ 4642 / 1000) : (1 / 2 ≤ cA y ∧ cA y ≤ 10 / 9 ∧ 0 ≤ cB y ∧ cB y ≤ 3) ∧
    -1 / 2 + 1 / 1000 ≤ cA y * S + cB y ∧ cA y * S + cB y ≤ nC y - 1 / 2 - 1 / 1000 := by
  cases y
  · rw [show cA false = 5 / 9 from rfl, show cB false = 227 / 250 from rfl, show nC false = 4 from rfl]
    refine ⟨by norm_num, by linarith only [s0], by norm_num; linarith only [s1]⟩
  · rw [show cA true = 10 / 9 from rfl, show cB true = 579 / 250 from rfl, show nC true = 8 from rfl]
    refine ⟨by norm_num, by linarith only [s0], by norm_num; linarith only [s1]⟩

private theorem cube_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  rcases le_or_gt a 0 with h0 | h0
  · exact h0.trans hb
  · exact le_of_pow_le_pow_left₀ (by norm_num) hb h

/-- The program against any solution near the polynomials. -/
private theorem trn_core (fma y : Bool) {f₀ f₁ : ℝ → ℝ} (sol : Sol f₀ f₁) {x : Binary64} {n : BitVec 32} (hx : Xs x) (n16 : 16 ≤ n.toNat)
    (h1 : tstF (s2F x (nF n)) (nF n * nF n) = false) (h2 : tstE (s2F x (nF n)) (nF n * nF n) = false)
    (T1 : ∀ {q S : ℝ}, 0 < q → q ^ 3 * (n.toNat : ℝ) ^ 2 = 1 → ∀ {c : ℕ}, c < 8 → (1125 * (c : ℝ) - 3168) / 1250 ≤ S → S ≤ (1125 * (c : ℝ) - 2043) / 1250 →
      0 < 1 + q * S → |K0 * √q * pT (1125 * c - 3168) (zT y c) q S - sN f₀ f₁ n.toNat (xT n.toNat q S)| ≤
        1 / 2 ^ 28 * (|sN f₀ f₁ n.toNat (xT n.toNat q S)| + 2 * |dN f₀ f₁ n.toNat (xT n.toNat q S)|))
    (T2 : ∀ {q S : ℝ}, 0 < q → q ^ 3 * (n.toNat : ℝ) ^ 2 = 1 → ∀ {c : ℕ}, c < 8 → (1125 * (c : ℝ) - 3168) / 1250 ≤ S → S ≤ (1125 * (c : ℝ) - 2043) / 1250 →
      |vT f₀ f₁ n.toNat q S / K0 - pV (1125 * c - 3168) (zT y c) q S| ≤ 1 / 2 ^ 24) :
    let v := trnF fma y (nF n) (s2F x (nF n))
    Fin64 v ∧ |val v - sN f₀ f₁ n.toNat (val x)| ≤ 9 / 10 ^ 9 * (|sN f₀ f₁ n.toNat (val x)| + 2 * |dN f₀ f₁ n.toNat (val x)|) := by
  intro v
  obtain ⟨fn, vn⟩ := nF_spec n
  obtain ⟨fs, es⟩ := s2F_err hx n
  have c1 := tst_false16 hx n16 h1
  have c2 := tstE_false hx n16 h2
  have nlt := n.isLt
  have nR : (16 : ℝ) ≤ n.toNat := by exact_mod_cast n16
  obtain ⟨q, q0, q3, q1, ql⟩ := q_ex n16 nlt
  have q1' : q ≤ 4 / 25 := q1.trans (by norm_num)
  have n0 : (0 : ℝ) < n.toNat := by linarith only [nR]
  set X := val x ^ 2 - (n.toNat : ℝ) ^ 2 with hX
  set S := X * q * q with hS
  have q6 : (n.toNat : ℝ) ^ 4 * q ^ 6 = 1 := by linear_combination (q ^ 3 * (n.toNat : ℝ) ^ 2 + 1) * q3
  have qp : 0 ≤ q ^ 6 := by positivity
  have S1 : S ≤ 4642 / 1000 := cube_le (by norm_num) (by
    have := mul_le_mul_of_nonneg_right c1 qp
    rw [show X ^ 3 * q ^ 6 = S ^ 3 by rw [hS]; ring,
      show 100 * (n.toNat : ℝ) ^ 4 * (1 + 1 / 2 ^ 41) * q ^ 6 = 100 * (1 + 1 / 2 ^ 41) * ((n.toNat : ℝ) ^ 4 * q ^ 6) by ring, q6] at this
    exact this.trans (by norm_num))
  have S0 : -(252 / 100) ≤ S := by
    have : -S ≤ 252 / 100 := cube_le (by norm_num) (by
      have := mul_le_mul_of_nonneg_right c2 qp
      rw [show ((n.toNat : ℝ) ^ 2 - val x ^ 2) ^ 3 * q ^ 6 = (-S) ^ 3 by rw [hS, hX]; ring,
        show 16 * (n.toNat : ℝ) ^ 4 * (1 + 1 / 2 ^ 41) * q ^ 6 = 16 * (1 + 1 / 2 ^ 41) * ((n.toNat : ℝ) ^ 4 * q ^ 6) by ring, q6] at this
      exact this.trans (by norm_num))
    linarith only [this]
  -- the arguments
  obtain ⟨fc, ec⟩ := cb_ok fma fn (by rw [vn]; exact nR) (by
    rw [vn, le_sub_iff_add_le]; exact_mod_cast (by omega : n.toNat + 1 ≤ 2 ^ 32)) q0 (by rw [vn]; exact q3)
  obtain ⟨fq, eq⟩ := q2_ok fc q0 q1' ql ec
  obtain ⟨⟨fA, vA⟩, fB, vB⟩ := wAB y
  obtain ⟨⟨A0, A1, B0, B1⟩, a0, a1⟩ := nums y S0 S1
  obtain ⟨fa, ea⟩ := tc_ok fma fs fq fA fB es eq q0 q1' ql hS.symm (abs_le.2 ⟨by linarith only [S0], by linarith only [S1]⟩) vA vB A0 A1 B0 B1
  obtain ⟨fu, u1, eu⟩ := u_ok fma fq q0 q1 ql eq
  change Fin64 (tcF fma y (s2F x (nF n)) (cbF fma (nF n) * cbF fma (nF n))) at fa
  change |val (tcF fma y (s2F x (nF n)) (cbF fma (nF n) * cbF fma (nF n))) - _| ≤ _ at ea
  rw [show v = cbF fma (nF n) * f64w 0x3fe15f5e5f4d07e4 * t2F fma (tT y) (txF y (tcF fma y (s2F x (nF n)) (cbF fma (nF n) * cbF fma (nF n))))
    (tcF fma y (s2F x (nF n)) (cbF fma (nF n) * cbF fma (nF n)) - (mgF (tcF fma y (s2F x (nF n)) (cbF fma (nF n) * cbF fma (nF n))) - f64w wMagic))
    (maM .nearest fma (cbF fma (nF n) * cbF fma (nF n)) (f64w 0x4029000000000000) (f64w 0xbff0000000000000)) from rfl]
  clear_value v
  generalize tcF fma y _ _ = a at *
  generalize maM .nearest fma _ (f64w 0x4029000000000000) _ = u at *
  have ea' : A0 = A0 := rfl
  obtain ⟨e1, e2⟩ := abs_le.1 ea
  obtain ⟨i, hi, ti, fd, vd, d1⟩ := tx_ok y fa (by norm_num at e1; linarith only [e1, a0, A1]) (by norm_num at e2; linarith only [e2, a1, A1])
  obtain ⟨⟨w1, w2⟩, cell⟩ := cells y hi
  have d1' : |val (a - (mgF a - f64w wMagic))| ≤ 1 := by rw [vd]; exact d1.trans (by norm_num)
  obtain ⟨fp, ep⟩ := t2_ok fma (by rw [len_ok]; omega) (by rw [len_ok]; cases y <;> decide) ti w1 w2 fd d1' fu u1
  rw [vd] at ep
  generalize t2F fma (tT y) _ _ u = p at *
  have Ap : 0 < cA y := by linarith only [A0]
  set S' := (val a - cB y) / cA y with hS'
  have aS' : cA y * S' + cB y = val a := by rw [hS']; field_simp; ring
  obtain ⟨c, hc, s0, s1, j, j0, j1, j2, r⟩ := cell (val a - i) q (val u) S' d1 q0 q1' u1 eu (by rw [aS']; ring)
  have dS : |S' - S| ≤ 4 / 10 ^ 10 := by
    refine le_of_mul_le_mul_left ?_ Ap
    rw [← abs_of_pos Ap, ← abs_mul, abs_of_pos Ap, show cA y * (S' - S) = val a - (cA y * S + cB y) by rw [← aS']; ring]
    exact ea
  have c7 : (c : ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.1 hc
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have I : S' ∈ Set.Icc (-1584 / 625 : ℝ) (2916 / 625) := ⟨by linarith only [s0, c0], by linarith only [s1, c7]⟩
  have I0 : S ∈ Set.Icc (-1584 / 625 : ℝ) (2916 / 625) := ⟨by linarith only [S0], by linarith only [S1]⟩
  have pos : ∀ {t : ℝ}, t ∈ Set.Icc (-1584 / 625 : ℝ) (2916 / 625) → 0 < 1 + q * t := fun ht => by
    have := mul_le_mul_of_nonneg_left ht.1 q0.le; linarith only [this, q1']
  obtain ⟨o1, o2⟩ := ode_near (TSol_of sol (by omega : 1 ≤ n.toNat) q0 q3) q0 q1' I0 I dS (by norm_num)
  have t1 := T1 q0 q3 hc s0 s1 (pos I)
  have t2 := T2 q0 q3 hc s0 s1
  -- the scale
  have C0 := mul_pos K0_pos (Real.sqrt_pos.2 q0)
  have k0 := K0_pos.ne'
  have s0' := (Real.sqrt_pos.2 q0).ne'
  have sf : ∀ t, sN f₀ f₁ n.toNat (xT n.toNat q t) = K0 * √q * (fT f₀ f₁ n.toNat q t / K0) := fun t => by rw [fT]; field_simp
  have sd : ∀ t, dN f₀ f₁ n.toNat (xT n.toNat q t) = K0 * √q * (vT f₀ f₁ n.toNat q t / K0 / q) := fun t => by rw [vT]; field_simp
  have mm : ∀ z : ℝ, |K0 * √q * z| = K0 * √q * |z| := fun z => by rw [abs_mul, abs_of_pos C0]
  have t1' : |fT f₀ f₁ n.toNat q S' / K0 - pT (1125 * c - 3168) (zT y c) q S'| ≤
      1 / 2 ^ 28 * (|fT f₀ f₁ n.toNat q S' / K0| + 2 * |vT f₀ f₁ n.toNat q S' / K0 / q|) := by
    rw [sf, sd, ← mul_sub, mm, mm, mm, abs_sub_comm] at t1
    refine le_of_mul_le_mul_left (t1.trans (le_of_eq (by ring))) C0
  have ex : xT n.toNat q S = val x := by
    have : 1 + q * S = (val x / n.toNat) ^ 2 := by
      rw [div_pow, eq_div_iff (by positivity), hS, hX]; linear_combination (val x ^ 2 - (n.toNat : ℝ) ^ 2) * q3
    rw [xT, this, Real.sqrt_sq (div_nonneg hx.p.le n0.le)]; field_simp
  have pb : |val p| ≤ 100 := by
    have b1 : |tv (val a - i) (val u) (rows9 (cw64 (tT y) i))| ≤ absS (rows9 (cw64 (tT y) i)) := tv_le (d1.trans (by norm_num)) u1 _
    have := abs_sub_abs_le_abs_sub (val p) (tv (val a - i) (val u) (rows9 (cw64 (tT y) i)))
    norm_num at ep; linarith only [this, b1, ep, w2]
  obtain ⟨fr, er⟩ := res_ok fc fp pb q0 q1' ql ec
  refine ⟨fr, ?_⟩
  have := trn_real q0 q1' ql o1 o2 t1' t2 j0 j1 j2 r ep C0 er
  rw [← ex, sf, sd]
  exact this.trans (le_of_eq (by rw [mul_div_assoc]))

/-- **`J_n`** in the transition region. -/
theorem trnJ_spec (fma : Bool) {x : Binary64} {n : BitVec 32} (hx : Xs x) (n16 : 16 ≤ n.toNat)
    (h1 : tstF (s2F x (nF n)) (nF n * nF n) = false) (h2 : tstE (s2F x (nF n)) (nF n * nF n) = false) :
    let v := trnF fma false (nF n) (s2F x (nF n))
    Fin64 v ∧ |val v - sN (jR 0) (jR 1) n.toNat (val x)| ≤ 9 / 10 ^ 9 * (|sN (jR 0) (jR 1) n.toNat (val x)| + 2 * |dN (jR 0) (jR 1) n.toNat (val x)|) :=
  trn_core fma false sol_j hx n16 h1 h2 (fun hq h3 _ hc s0 s1 z => by
    rw [sN_jR _ (xT_pos (by omega) z)]; exact trans_j n16 hq h3 hc s0 s1) fun hq h3 _ hc s0 s1 => transV_j n16 hq h3 hc s0 s1

/-- **`Y_n`** in the transition region. -/
theorem trnY_spec (fma : Bool) {x : Binary64} {n : BitVec 32} (hx : Xs x) (n16 : 16 ≤ n.toNat)
    (h1 : tstF (s2F x (nF n)) (nF n * nF n) = false) (h2 : tstE (s2F x (nF n)) (nF n * nF n) = false) :
    let v := trnF fma true (nF n) (s2F x (nF n))
    Fin64 v ∧ |val v - sN (yR 0) (yR 1) n.toNat (val x)| ≤ 9 / 10 ^ 9 * (|sN (yR 0) (yR 1) n.toNat (val x)| + 2 * |dN (yR 0) (yR 1) n.toNat (val x)|) :=
  trn_core fma true sol_y hx n16 h1 h2 (fun hq h3 _ hc s0 s1 z => by
    rw [sN_yR _ (xT_pos (by omega) z)]; exact trans_y n16 hq h3 hc s0 s1) fun hq h3 _ hc s0 s1 => transV_y n16 hq h3 hc s0 s1

end Mathri.Special.BesselN.F32
