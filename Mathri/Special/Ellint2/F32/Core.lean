/-
The core of `ellint_2f`: `E(φ)/sin φ` from `c = |cos φ|`, `q = 1 - k² sin²φ`, `s2 = sin²φ`, `m = k²`, `m1 = 1 - m` (`corE`), within
`4.6·10^-9` relatively (`corE_ok`). Three halvings of the angle, or six for `q < 0.05`, as in `Mathri.Special.Ellint1.F32.Core`; they also
sum `S = Σ 2^(j-1)/(z_j √z_(j-1))` (`triS`). With `W = x + y + 3z`,

    E/sin φ = F/sin φ - m s2·(S + 2^n 5√5/(W√W)·Q(s2/W)),        `Q`: `Mathri.Real.EllSer.serD3`.
-/
module

public import Mathri.Special.Ellint1.F32.Fn
public import Mathri.Special.Ellint2.F32.Ser
import Mathri.Special.Real.EllRed
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.Ellint2.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Real.EllSer Mathri.Special.Ellint1.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- The word of `2^i`. -/
def pw (i : ℕ) : ℕ := 0x3ff0000000000000 + i * 2 ^ 52

/-- `n` halvings from the `i`th, and the sum. -/
def triS : ℕ → ℕ → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64 × Binary64 × Binary64
  | 0, _, x, y, z, S => (x, y, z, S)
  | n + 1, i, x, y, z, S =>
    let r := stp x y z
    triS n (i + 1) r.2.1 r.2.2.1 r.2.2.2 (S + d64 (pw i) / (r.2.2.2 * r.1))

/-- The integral of the second kind less that of the first, over `-m·sin³φ`. -/
def endV (Q : Binary64 → Binary64) (C5 : ℕ) (r : Binary64 × Binary64 × Binary64) (s2 : Binary64) : Binary64 :=
  let W := r.1 + r.2.1 + d64 0x4008000000000000 * r.2.2
  d64 C5 / (W * ExecFloat.Binary.sqrt W) * Q (s2 / W)

def armE (P Q : Binary64 → Binary64) (n C C5 : ℕ) (c q s2 m : Binary64) : Binary64 :=
  let f := fst c (ExecFloat.Binary.sqrt q)
  let r := triS (n - 1) 1 f.1 f.2.1 f.2.2 (d64 0x3ff0000000000000 / f.2.2)
  endF P C (r.1, r.2.1, r.2.2.1) s2 - m * s2 * (r.2.2.2 + endV Q C5 (r.1, r.2.1, r.2.2.1) s2)

def corE (b : Bool) (c q s2 m m1 : Binary64) : Binary64 :=
  if q < d64 0x3fa999999999999a then armE (fun t => p3 b t m m1) (fun t => d3 b t m) 6 0x405bb67ae8584caa 0x40865c55827df1d2 c q s2 m
  else armE (fun t => p3 b t m m1) (fun t => d3 b t m) 3 0x402bb67ae8584caa 0x40565c55827df1d2 c q s2 m

/-! ## The sum -/

variable {m σ : ℝ} {c q s2 mf m1 : Binary64}

theorem pw_ap {i : ℕ} (hi : i ≤ 5) : Ap 0 8 (d64 (pw i)) (2 ^ i) := by
  have : decodes (pw i) ((2 : ℚ) ^ i) = true := by interval_cases i <;> decide +kernel
  obtain ⟨f, e⟩ := of_decodes this
  push_cast at e
  have a : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  exact Ap.exact f e (by positivity) (.inr (le_trans (by norm_num) a)) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem triS_spec : ∀ (n i : ℕ) {k ks : ℝ} {j ns : ℕ} {x y z S : Binary64}, Tri m σ (zs m σ i) k j x y z → Ap ks ns S (sumS m σ i) → 0 ≤ k →
    k + 8 * n ≤ 9000 → 14000 ≤ ks → ks + n ≤ 2 ^ 20 → i + n ≤ 6 → j + n ≤ 80 → 260 ≤ ns → ns + n ≤ 400 →
    Tri m σ (zs m σ (i + n)) (k + 8 * n) (j + n) (triS n i x y z S).1 (triS n i x y z S).2.1 (triS n i x y z S).2.2.1 ∧
      Ap (ks + n) (ns + n) (triS n i x y z S).2.2.2 (sumS m σ (i + n))
  | 0, i, k, ks, j, ns, x, y, z, S, h, hS, _, _, _, _, _, _, _, _ => by simpa [triS] using And.intro h hS
  | n + 1, i, k, ks, j, ns, x, y, z, S, h, hS, h0, hk, hs, hs', hi, hj, hn, hn' => by
    push_cast at hk hs'
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have k9 : k ≤ 9000 := by linarith only [hk, n0]
    obtain ⟨Z, T⟩ := stp_spec h h0 (by norm_num; linarith only [k9]) (by omega)
    have p := T.hz.mul Z (by linarith only [h0]) (by linarith only [h0]) (by norm_num; linarith only [k9]) (by norm_num; linarith only [k9]) (by omega)
    have pp : 0 < nextZ m σ (zs m σ i) * √(zs m σ i) := mul_pos h.st.next.z0 (Real.sqrt_pos.2 h.st.z0)
    have d := (pw_ap (i := i) (by omega)).div p pp le_rfl (by linarith only [h0]) (by norm_num) (by norm_num; linarith only [k9]) (by omega)
    have a := hS.add (d.mono (k' := ks) (n' := ns) (by linarith only [hs, k9]) (by omega)) (by linarith only [hs', n0]) (by omega)
    have := triS_spec n (i + 1) T a (by linarith only [h0]) (by linarith only [hk]) (by linarith only [hs]) (by linarith only [hs']) (by omega) (by omega) (by omega) (by omega)
    rw [show i + (n + 1) = i + 1 + n by omega, show k + 8 * ((n + 1 : ℕ) : ℝ) = k + 8 + 8 * n by push_cast; ring,
      show ks + ((n + 1 : ℕ) : ℝ) = ks + 1 + n by push_cast; ring, show j + (n + 1) = j + 1 + n by omega, show ns + (n + 1) = ns + 1 + n by omega]
    exact this

theorem one_le_zs (h : StZ m σ 1) : ∀ n, 1 ≤ zs m σ n
  | 0 => le_rfl
  | n + 1 => (one_le_zs h n).trans (zs_st h n).le_next

theorem sumS_le (h : StZ m σ 1) : ∀ n, 0 ≤ sumS m σ n ∧ sumS m σ n ≤ 2 ^ n - 1
  | 0 => by simp [sumS]
  | n + 1 => by
    obtain ⟨a, b⟩ := sumS_le h n
    have r := Real.one_le_sqrt.2 (one_le_zs h n)
    have p := one_le_mul_of_one_le_of_one_le (one_le_zs h (n + 1)) r
    have t : 2 ^ n / (zs m σ (n + 1) * √(zs m σ n)) ≤ 2 ^ n := div_le_self (by positivity) p
    have t0 : 0 ≤ 2 ^ n / (zs m σ (n + 1) * √(zs m σ n)) := div_nonneg (by positivity) (by linarith only [p])
    simp only [sumS]
    rw [pow_succ]
    constructor <;> linarith only [a, b, t, t0]

/-- The halvings of the program. -/
theorem halvS_spec (h : CorIn m σ c q s2 mf m1) (n : ℕ) (hn : n ≤ 5) :
    let f := fst c (ExecFloat.Binary.sqrt q)
    let r := triS n 1 f.1 f.2.1 f.2.2 (d64 0x3ff0000000000000 / f.2.2)
    Tri m σ (zs m σ (n + 1)) (8200 + 8 * n) (65 + n) r.1 r.2.1 r.2.2.1 ∧ Ap (14000 + n) (260 + n) r.2.2.2 (sumS m σ (n + 1)) := by
  intro f r
  have D := (h.hq.mono le_rfl (by norm_num : 64 ≤ 2 * 32)).sqrt (by norm_num) (by norm_num)
  have a := fst_spec h.st (k := 4098) (j := 63) (h.hc.mono (by norm_num) le_rfl) (D.mono (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have n5 : (n : ℝ) ≤ 5 := by exact_mod_cast hn
  have s := (one_ap le_rfl 0).div a.hz (zs_st h.st 1).z0 le_rfl (by norm_num) (by norm_num) (by norm_num) (by omega)
  have e : sumS m σ 1 = 1 / zs m σ 1 := by simp [sumS, zs]
  rw [← e] at s
  have := triS_spec n 1 a (s.mono (k' := 14000) (n' := 260) (by norm_num) (by norm_num)) (by norm_num) (by norm_num; linarith only [n5]) le_rfl
    (by norm_num; linarith only [n5]) (by omega) (by omega) le_rfl (by omega)
  rw [show 1 + n = n + 1 by omega, show (2 : ℝ) * 4098 + 4 = 8200 by norm_num] at this
  exact this

/-! ## The end -/

/-- **`E/sin φ`** after `n + 1` halvings. -/
theorem E_ser (h : StZ m σ 1) (s0 : 0 < σ) (n : ℕ) {W I : ℝ} (hW : W = 5 * zs m σ (n + 1) - (1 + m) * σ) {β : ℝ} (hβ : β = (1 + m) / 5)
    (hI : incF m (Real.arcsin √σ) = √σ * I) :
    incE m (Real.arcsin √σ) = √σ * (I - m * σ * (sumS m σ (n + 1) + 2 ^ (n + 1) * (5 * √5) / (W * √W) * ∫ w in (0 : ℝ)..1, w ^ 2 *
      (√(1 - (-((m - 10 * β ^ 2) * (5 * (σ / W)) ^ 2 * (w ^ 2) ^ 2 + (3 * β * m - 20 * β ^ 3) * (5 * (σ / W)) ^ 3 * (w ^ 2) ^ 3 +
        (3 * β ^ 2 * m - 15 * β ^ 4) * (5 * (σ / W)) ^ 4 * (w ^ 2) ^ 4 + (β ^ 3 * m - 4 * β ^ 5) * (5 * (σ / W)) ^ 5 * (w ^ 2) ^ 5))))⁻¹)) := by
  have z := zs_st h (n + 1)
  have hz := zs_lt h n
  have c1 := incE_chain h (n + 1)
  have c2 := incF_chain h (n + 1)
  set ζ := zs m σ (n + 1)
  have W0 : 0 < W := by rw [hW]; linarith only [z.y, hz, z.z0]
  have T : 5 * (σ / W) = σ / (ζ - β * σ) := by
    rw [show W = 5 * (ζ - β * σ) by rw [hW, hβ]; ring] at W0 ⊢
    have : 0 < ζ - β * σ := by linarith only [W0]
    field_simp
  have e := E_end z hz hβ T
  rw [c1, e, mul_sub, ← c2, hI]
  have r5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have rs := Real.sq_sqrt s0.le
  have rW := Real.sqrt_pos.2 W0
  have rW2 := Real.sq_sqrt W0.le
  have k : 5 * (σ / W) * √(5 * (σ / W)) = √σ * σ * ((5 * √5) / (W * √W)) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div s0.le]; field_simp
  rw [k]
  ring

private theorem coef {t T β : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (hβ : β = (1 + m) / 5) (T0 : 0 ≤ T) (hT : T ≤ t) :
    |(m - 10 * β ^ 2) * T ^ 2| ≤ 3 / 5 * t ^ 2 ∧ |(3 * β * m - 20 * β ^ 3) * T ^ 3| ≤ 1 / 5 * t ^ 3 ∧
      |(3 * β ^ 2 * m - 15 * β ^ 4) * T ^ 4| ≤ 1 / 5 * t ^ 4 ∧ |(β ^ 3 * m - 4 * β ^ 5) * T ^ 5| ≤ 1 / 20 * t ^ 5 := by
  have key : ∀ {k : ℝ} {K : ℝ} (n : ℕ), |k| ≤ K → |k * T ^ n| ≤ K * t ^ n := fun n hk => by
    rw [abs_mul, abs_of_nonneg (pow_nonneg T0 n)]
    exact mul_le_mul hk (pow_le_pow_left₀ T0 hT n) (pow_nonneg T0 n) ((abs_nonneg _).trans hk)
  have b0 : 1 / 5 ≤ β := by rw [hβ]; linarith only [m0]
  have b1 : β ≤ 2 / 5 := by rw [hβ]; linarith only [m1]
  have em : m = 5 * β - 1 := by rw [hβ]; ring
  have u := mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b1)
  have b2 : β ^ 2 ≤ 4 / 25 := by nlinarith only [b0, b1]
  have b2' : 1 / 25 ≤ β ^ 2 := by nlinarith only [b0]
  have b3 : 0 ≤ β ^ 3 := by positivity
  refine ⟨key 2 ?_, key 3 ?_, key 4 ?_, key 5 ?_⟩ <;> rw [em]
  · rw [abs_le]; constructor <;> nlinarith only [u, b0, b1]
  · rw [show 3 * β * (5 * β - 1) - 20 * β ^ 3 = β * (15 * β - 3 - 20 * β ^ 2) by ring, abs_mul, abs_of_nonneg (by linarith only [b0] : 0 ≤ β)]
    have : |15 * β - 3 - 20 * β ^ 2| ≤ 4 / 5 + 1 / 100 := by rw [abs_le]; constructor <;> nlinarith only [u, b0, b1]
    rcases le_or_gt β (6 / 25) with h | h
    · exact (mul_le_mul h this (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · rcases le_or_gt β (3 / 10) with g | g
      · have w : |15 * β - 3 - 20 * β ^ 2| ≤ 14 / 25 := by rw [abs_le]; constructor <;> nlinarith only [h, g]
        exact (mul_le_mul g w (abs_nonneg _) (by norm_num)).trans (by norm_num)
      · have w : |15 * β - 3 - 20 * β ^ 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> nlinarith only [g, b1]
        exact (mul_le_mul b1 w (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [show 3 * β ^ 2 * (5 * β - 1) - 15 * β ^ 4 = β ^ 2 * (15 * β - 3 - 15 * β ^ 2) by ring, abs_mul, abs_of_nonneg (by positivity)]
    have : |15 * β - 3 - 15 * β ^ 2| ≤ 3 / 5 := by rw [abs_le]; constructor <;> nlinarith only [u, b0, b1]
    exact (mul_le_mul b2 this (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [show β ^ 3 * (5 * β - 1) - 4 * β ^ 5 = β ^ 2 * (β * (5 * β - 1 - 4 * β ^ 2)) by ring, abs_mul, abs_of_nonneg (by positivity)]
    have : |5 * β - 1 - 4 * β ^ 2| ≤ 9 / 25 := by rw [abs_le]; constructor <;> nlinarith only [u, b0, b1]
    have w : |β * (5 * β - 1 - 4 * β ^ 2)| ≤ 2 / 5 * (9 / 25) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [b0] : 0 ≤ β)]; exact mul_le_mul b1 this (abs_nonneg _) (by norm_num)
    exact (mul_le_mul b2 w (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem c5_ap {C : ℕ} {Q : ℚ} {n : ℕ} (h : decodes C Q = true) (hQ : Q = 3146985909450985 / 281474976710656 * 2 ^ n) (hn : n ≤ 6) :
    Ap 1 12 (d64 C) (2 ^ n * (5 * √5)) := by
  obtain ⟨f, e⟩ := of_decodes h
  have r0 := Real.sqrt_nonneg 5
  have a1 : 5 * √5 ≤ 3146985909450985 / 281474976710656 * (1 + 1 / 2 ^ 53) := by
    have : √5 ≤ 3146985909450985 / 281474976710656 * (1 + 1 / 2 ^ 53) / 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith only [this]
  have a2 : 3146985909450985 / 281474976710656 * (1 - 1 / 2 ^ 53) ≤ 5 * √5 := by
    have : 3146985909450985 / 281474976710656 * (1 - 1 / 2 ^ 53) / 5 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [this]
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have p1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have p6 : (2 : ℝ) ^ n ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hn
  refine ⟨f, by positivity, .inr ?_, ?_, ?_⟩
  · have := mul_le_mul p1 a2 (by norm_num) p.le
    exact le_trans (by norm_num) this
  · exact (mul_le_mul p6 a1 (by positivity) (by positivity)).trans (by norm_num)
  · rw [show val (d64 C) = val (ExecFloat.Binary.ofNatBits C) from rfl, e, hQ]
    push_cast
    rw [show (3146985909450985 / 281474976710656 * 2 ^ n - 2 ^ n * (5 * √5) : ℝ) = 2 ^ n * (3146985909450985 / 281474976710656 - 5 * √5) by ring,
      abs_mul, abs_of_pos p, show 1 / 2 ^ 52 * (2 ^ n * (5 * √5)) = 2 ^ n * (1 / 2 ^ 52 * (5 * √5)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    rw [abs_le]
    constructor <;> linarith only [a1, a2]

/-- **The term of `Q`.** -/
theorem endV_spec {Q : Binary64 → Binary64} {C5 n : ℕ} {k : ℝ} {j : ℕ} {ζ Qv I T W K κ δ : ℝ} {r : Binary64 × Binary64 × Binary64}
    (h : Tri m σ ζ k j r.1 r.2.1 r.2.2) (hs : Ap 8192 128 s2 σ) (hC : Ap 1 12 (d64 C5) (2 ^ n * (5 * √5))) (hx : σ < ζ)
    (k0 : 0 ≤ k) (hk : k ≤ 10000) (hj : j ≤ 75) (hj4 : 8 ≤ j) (hW : W = 5 * ζ - (1 + m) * σ) (hT : T = σ / W) (T1 : T ≤ 26 / 1000)
    (hQ : ∀ t : Binary64, Fin64 t → |val t - T| ≤ 1 / 2 ^ 38 → Fin64 (Q t) ∧ |val (Q t) - Qv| ≤ 1 / 2 ^ 38) (hI : |I - Qv| ≤ δ)
    (Q1 : |Qv| ≤ 1 / 2) (hK : K = 2 ^ n * (5 * √5) / (W * √W)) (K1 : K ≤ κ) (hκ : κ ≤ 3 / 2) :
    Fin64 (endV Q C5 r s2) ∧ |val (endV Q C5 r s2) - K * I| ≤ κ * δ + 1 / 2 ^ 36 := by
  have hk1 : k ≤ 2 ^ 20 := hk.trans (by norm_num)
  obtain ⟨f3, e3⟩ := of_decodes (w := 0x4008000000000000) (q := 3) (by decide +kernel)
  have a3 : Ap 0 2 (d64 0x4008000000000000) 3 := Ap.exact f3 (by exact_mod_cast e3) (by norm_num) (.inr (by norm_num)) (by norm_num)
  have z3 := a3.mul h.hz le_rfl k0 (by norm_num) hk1 (by omega)
  have A := ((h.hx.add h.hy hk1 (by omega)).mono (by linarith only [] : k + 1 ≤ 0 + k + 2) (by omega : 2 * j + 1 ≤ 2 + 2 * j)).add z3
    (by norm_num; linarith only [hk]) (by omega)
  rw [show ζ - σ + (ζ - m * σ) + 3 * ζ = W by rw [hW]; ring] at A
  have A := A.mono (k' := 10003) (n' := 2 * (j + 2)) (by linarith only [hk]) (by omega)
  have W0 : 0 < W := by rw [hW]; linarith only [h.st.y, hx, h.st.z0]
  have t := hs.div A W0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
  have rt := A.sqrt (by norm_num) (by omega)
  have p := A.mul rt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
  have q := hC.div p (mul_pos W0 (Real.sqrt_pos.2 W0)) zero_le_one (by norm_num) (by norm_num) (by norm_num) (by omega)
  rw [← hT] at t
  rw [← hK] at q
  have T0 : 0 ≤ T := t.nn
  have et := t.err.trans (mul_le_mul_of_nonneg_left T1 (by positivity))
  obtain ⟨fP, eP⟩ := hQ _ t.fin (et.trans (by norm_num))
  unfold endV
  simp only
  set y := Q (s2 / (r.1 + r.2.1 + d64 0x4008000000000000 * r.2.2))
  set d := d64 C5 / ((r.1 + r.2.1 + d64 0x4008000000000000 * r.2.2) * ExecFloat.Binary.sqrt (r.1 + r.2.1 + d64 0x4008000000000000 * r.2.2))
  have K0 : 0 ≤ K := q.nn
  have K2 : K ≤ 3 / 2 := K1.trans hκ
  have eq : |val d - K| ≤ 1 / 2 ^ 37 * (3 / 2) :=
    q.err.trans (mul_le_mul (by norm_num) K2 K0 (by positivity))
  have ap : |val y| ≤ 51 / 100 := by
    have := abs_sub_abs_le_abs_sub (val y) Qv; linarith only [this, eP, Q1, show (1 : ℝ) / 2 ^ 38 ≤ 1 / 100 by norm_num]
  have ad : |val d| ≤ 2 := by
    have := abs_le.1 eq
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, K0, K2]
  have b := mul_le_mul ad ap (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at b
  obtain ⟨f, e⟩ := mul_ok q.fin fP (b.trans (by norm_num))
  refine ⟨f, ?_⟩
  rw [e]
  have e1 := rn_err (val d * val y)
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans hI
  have e2 : |val d * val y - K * I| ≤ 1 / 2 ^ 37 * (3 / 2) * (51 / 100) + (3 / 2 * (1 / 2 ^ 38) + κ * δ) := by
    rw [show val d * val y - K * I = (val d - K) * val y + (K * (val y - Qv) + K * (Qv - I)) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [abs_mul]; exact mul_le_mul eq ap (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_nonneg K0]; exact mul_le_mul K2 eP (abs_nonneg _) (by norm_num)
    · rw [abs_mul, abs_of_nonneg K0, abs_sub_comm]; exact mul_le_mul K1 hI (abs_nonneg _) (K0.trans K1)
  refine (abs_sub_le _ (val d * val y) _).trans ?_
  linarith only [e1, e2, b]

private theorem ab_le {T t : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (T0 : 0 ≤ T) (hT : T ≤ t) :
    |3 * (1 - m + m ^ 2) * T ^ 2| ≤ 3 * t ^ 2 ∧ |(2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3| ≤ 2 * t ^ 3 := by
  have p2 := pow_le_pow_left₀ T0 hT 2
  have p3 := pow_le_pow_left₀ T0 hT 3
  have q0 : 0 ≤ 1 - m + m ^ 2 := by nlinarith only [m0, m1]
  have q1 : 1 - m + m ^ 2 ≤ 1 := by nlinarith only [m0, m1]
  constructor
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith only [q1]) p2 (by positivity) (by norm_num)
  · rw [abs_mul, abs_of_nonneg (pow_nonneg T0 3)]
    refine mul_le_mul ?_ p3 (by positivity) (by norm_num)
    have e : (2 - m) * (1 - 2 * m) * (1 + m) = (2 + m * (1 - m)) * (1 - 2 * m) := by ring
    have a0 := mul_nonneg m0 (sub_nonneg.2 m1)
    rw [e, abs_le]
    constructor
    · nlinarith only [mul_nonneg a0 m0, mul_nonneg a0 (sub_nonneg.2 m1), m1, m0, a0]
    · nlinarith only [mul_nonneg a0 m0, mul_nonneg a0 (sub_nonneg.2 m1), m1, m0, a0]

private theorem ser_one {a b : ℝ} {X Y : ℚ} (h : LeL [a, b] [X, Y])
    (hb : bdM [X, Y] (serF3.tail) ≤ 1 / 10) : |itM [a, b] 0 serF3 - 1| ≤ 2 / 100 := by
  have := itM_le h 0 2 (l := serF3.tail) (by decide)
  have hb' := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at hb' this
  rw [show serF3 = (1, [0, 0], 0) :: serF3.tail from rfl, itM_cons,
    show ((1 : ℚ) : ℝ) * mon [a, b] [0, 0] / (2 * ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1) = 1 by norm_num [mon], add_sub_cancel_left]
  refine this.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  linarith only [hb']

/-- The difference of the two parts. -/
private theorem comb {A V Sf mf s2 : Binary64} {RI M S U δ₁ δ₂ : ℝ} (fA : Fin64 A) (fV : Fin64 V) (fm : Fin64 mf) (fs : Fin64 s2) (fS : Fin64 Sf)
    (eA : |val A - RI| ≤ δ₁) (eV : |val V - U| ≤ δ₂) (eS : |val Sf - S| ≤ 1 / 2 ^ 32) (h1 : δ₁ ≤ 1 / 2 ^ 20) (h2 : δ₂ ≤ 1 / 2 ^ 20)
    (eM : |val mf * val s2 - M| ≤ 1 / 2 ^ 39) (M0 : 0 ≤ M) (M1 : M ≤ 1) (S0 : 0 ≤ S) (S1 : S ≤ 63) (U0 : 0 ≤ U) (U1 : U ≤ 1)
    (R0 : 0 ≤ RI) (R1 : RI ≤ 21) :
    Fin64 (A - mf * s2 * (Sf + V)) ∧ |val (A - mf * s2 * (Sf + V)) - (RI - M * (S + U))| ≤ δ₁ + δ₂ + 1 / 2 ^ 32 + 1 / 2 ^ 32 + 1 / 2 ^ 36 := by
  have c20 : (1 : ℝ) / 2 ^ 20 ≤ 1 / 100 := by norm_num
  have c32 : (1 : ℝ) / 2 ^ 32 ≤ 1 / 100 := by norm_num
  have c39 : (1 : ℝ) / 2 ^ 39 ≤ 1 / 100 := by norm_num
  have bM : |val mf * val s2| ≤ 2 := by
    have := abs_le.1 eM; rw [abs_le]; constructor <;> linarith only [this.1, this.2, M0, M1, c39]
  obtain ⟨f1, e1⟩ := mul_ok fm fs (bM.trans (by norm_num))
  have r1 := rn_err (val mf * val s2)
  rw [← e1] at r1
  have bSV : |val Sf + val V| ≤ 65 := by
    have u := abs_le.1 eS; have := abs_le.1 eV
    rw [abs_le]; constructor <;> linarith only [u.1, u.2, this.1, this.2, S0, S1, U0, U1, c20, c32, h2]
  obtain ⟨f2, e2⟩ := add_ok fS fV (bSV.trans (by norm_num))
  have r2 := rn_err (val Sf + val V)
  rw [← e2] at r2
  set P := mf * s2
  set Z := Sf + V
  have eP : |val P - M| ≤ 1 / 2 ^ 38 + 1 / 2 ^ 51 := by
    have := abs_sub_le (val P) (val mf * val s2) M; linarith only [this, r1, bM, eM]
  have eZ : |val Z - (S + U)| ≤ 1 / 2 ^ 32 + δ₂ + 1 / 2 ^ 46 := by
    have a := abs_sub_le (val Z) (val Sf + val V) (S + U)
    have b : |val Sf + val V - (S + U)| ≤ |val Sf - S| + |val V - U| := by
      rw [show val Sf + val V - (S + U) = (val Sf - S) + (val V - U) by ring]; exact abs_add_le _ _
    linarith only [a, b, r2, bSV, eS, eV]
  have bZ : |val Z| ≤ 66 := by
    have := abs_sub_abs_le_abs_sub (val Z) (S + U)
    rw [abs_of_nonneg (by linarith only [S0, U0] : 0 ≤ S + U)] at this
    linarith only [this, eZ, S1, U1, h2, c20, c32]
  have ePZ : |val P * val Z - M * (S + U)| ≤ (1 / 2 ^ 38 + 1 / 2 ^ 51) * 66 + (1 / 2 ^ 32 + δ₂ + 1 / 2 ^ 46) := by
    rw [show val P * val Z - M * (S + U) = (val P - M) * val Z + M * (val Z - (S + U)) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul eP bZ (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_nonneg M0]; exact (mul_le_of_le_one_left (abs_nonneg _) M1).trans eZ
  have bMSU : |M * (S + U)| ≤ 64 := by
    rw [abs_mul, abs_of_nonneg M0, abs_of_nonneg (by linarith only [S0, U0] : 0 ≤ S + U)]
    exact (mul_le_mul M1 (by linarith only [S1, U1] : S + U ≤ 64) (by linarith only [S0, U0]) zero_le_one).trans (by norm_num)
  have bPZ : |val P * val Z| ≤ 66 := by
    have := abs_sub_abs_le_abs_sub (val P * val Z) (M * (S + U))
    linarith only [this, ePZ, bMSU, h2, c20, c32, show ((1 : ℝ) / 2 ^ 38 + 1 / 2 ^ 51) * 66 + 1 / 2 ^ 46 ≤ 1 / 100 by norm_num]
  obtain ⟨f3, e3⟩ := mul_ok f1 f2 (bPZ.trans (by norm_num))
  have r3 := rn_err (val P * val Z)
  rw [← e3] at r3
  set Y := P * Z
  have bA : |val A| ≤ 22 := by
    have := abs_le.1 eA; rw [abs_le]; constructor <;> linarith only [this.1, this.2, R0, R1, h1, c20]
  have bY : |val Y| ≤ 67 := by
    have := abs_sub_abs_le_abs_sub (val Y) (val P * val Z)
    linarith only [this, r3, bPZ, show (1 : ℝ) / 2 ^ 53 * 66 + 1 / 2 ^ 200 ≤ 1 by norm_num]
  have bAY : |val A - val Y| ≤ 89 := (abs_sub _ _).trans (by linarith only [bA, bY])
  obtain ⟨f4, e4⟩ := sub_ok fA f3 (bAY.trans (by norm_num))
  have r4 := rn_err (val A - val Y)
  rw [← e4] at r4
  refine ⟨f4, ?_⟩
  have a := abs_sub_le (val (A - Y)) (val A - val Y) (RI - M * (S + U))
  have b : |val A - val Y - (RI - M * (S + U))| ≤ |val A - RI| + (|val Y - val P * val Z| + |val P * val Z - M * (S + U)|) := by
    rw [show val A - val Y - (RI - M * (S + U)) = (val A - RI) - ((val Y - val P * val Z) + (val P * val Z - M * (S + U))) by ring]
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  norm_num at a b r4 bAY r3 bPZ ePZ eA ⊢
  linarith only [a, b, r4, bAY, r3, bPZ, ePZ, eA]

/-- One arm. -/
private theorem arm (h : CorIn m σ c q s2 mf m1) (s0 : 0 < σ) {n C C5 : ℕ} (hn : n ≤ 5) {P Q : Binary64 → Binary64} {t t' δ δ' ρ κ : ℝ}
    {X Y X2 X3 X4 X5 : ℚ} (hC : Ap 1 8 (d64 C) (2 ^ (n + 1) * √3)) (hC5 : Ap 1 12 (d64 C5) (2 ^ (n + 1) * (5 * √5)))
    (t0 : 0 < t) (t1 : t ≤ 18 / 100) (t0' : 0 < t') (t1' : t' ≤ 26 / 1000)
    (hz : 1 / t ≤ 3 * zs m σ (n + 1) - (1 + m) * σ) (hz' : 1 / t' ≤ 5 * zs m σ (n + 1) - (1 + m) * σ)
    (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 20) (hR : (2 ^ (n + 1) * √3) ^ 2 ≤ ρ ^ 2 * (3 * zs m σ (n + 1) - (1 + m) * σ))
    (κ0 : 0 ≤ κ) (κ1 : κ ≤ 3 / 2) (hK : (2 ^ (n + 1) * (5 * √5)) ^ 2 ≤ κ ^ 2 * (5 * zs m σ (n + 1) - (1 + m) * σ) ^ 3)
    (hX : 3 * t ^ 2 ≤ X) (hY : 2 * t ^ 3 ≤ Y) (hX2 : 3 / 5 * (5 * t') ^ 2 ≤ X2) (hX3 : 1 / 5 * (5 * t') ^ 3 ≤ X3) (hX4 : 1 / 5 * (5 * t') ^ 4 ≤ X4)
    (hX5 : 1 / 20 * (5 * t') ^ 5 ≤ X5)
    (hs : ∀ a b : ℝ, LeL [a, b] [X, Y] → |(∫ w in (0 : ℝ)..1, w ^ 0 * (√(1 - (a * (w ^ 2) ^ 2 + b * (w ^ 2) ^ 3)))⁻¹) - itM [a, b] 0 serF3| ≤ δ)
    (hs' : ∀ a b c d : ℝ, LeL [a, b, c, d] [X2, X3, X4, X5] → |(∫ w in (0 : ℝ)..1, w ^ 2 * (√(1 - (-(a * (w ^ 2) ^ 2 + b * (w ^ 2) ^ 3 +
      c * (w ^ 2) ^ 4 + d * (w ^ 2) ^ 5))))⁻¹) - itM [a, b, c, d] 2 serD3| ≤ δ')
    (hδ : δ ≤ 1 / 2 ^ 30) (hδ' : δ' ≤ 1 / 2 ^ 20) (hb : bdM [X, Y] serF3.tail ≤ 1 / 10) (hb' : bdM [X2, X3, X4, X5] serD3 ≤ 3 / 2)
    (tot : ρ * (1 / 2 ^ 34 * (102 / 100) + δ) + κ * δ' + 1 / 2 ^ 36 + 1 / 2 ^ 32 + 1 / 2 ^ 32 + 1 / 2 ^ 36 ≤ 46 / 10 ^ 10)
    (hP : ∀ (u : Binary64) (T : ℝ), PIn u mf m1 T m →
      Fin64 (P u) ∧ |val (P u) - itM [3 * (1 - m + m ^ 2) * T ^ 2, (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3] 0 serF3| ≤ 1 / 2 ^ 36)
    (hQ : ∀ (u : Binary64) (T β : ℝ), Fin64 u → 0 ≤ T → T ≤ 26 / 1000 → |val u - T| ≤ 1 / 2 ^ 38 → β = (1 + m) / 5 →
      Fin64 (Q u) ∧ |val (Q u) - itM [(m - 10 * β ^ 2) * (5 * T) ^ 2, (3 * β * m - 20 * β ^ 3) * (5 * T) ^ 3,
        (3 * β ^ 2 * m - 15 * β ^ 4) * (5 * T) ^ 4, (β ^ 3 * m - 4 * β ^ 5) * (5 * T) ^ 5] 2 serD3| ≤ 1 / 2 ^ 38) :
    ∃ F, incE m (Real.arcsin √σ) = √σ * F ∧ Cl (armE P Q (n + 1) C C5 c q s2 mf) F := by
  have H := halvS_spec h n hn
  simp only at H
  have key : armE P Q (n + 1) C C5 c q s2 mf = (let r := triS n 1 (fst c (ExecFloat.Binary.sqrt q)).1 (fst c (ExecFloat.Binary.sqrt q)).2.1 (fst c (ExecFloat.Binary.sqrt q)).2.2 (d64 0x3ff0000000000000 / (fst c (ExecFloat.Binary.sqrt q)).2.2)
      endF P C (r.1, r.2.1, r.2.2.1) s2 - mf * s2 * (r.2.2.2 + endV Q C5 (r.1, r.2.1, r.2.2.1) s2)) := rfl
  generalize triS n 1 (fst c (ExecFloat.Binary.sqrt q)).1 (fst c (ExecFloat.Binary.sqrt q)).2.1 (fst c (ExecFloat.Binary.sqrt q)).2.2 (d64 0x3ff0000000000000 / (fst c (ExecFloat.Binary.sqrt q)).2.2) = r at H key
  obtain ⟨H, HS⟩ := H
  have hx := zs_lt h.st n
  have e := F_ser h.st n rfl
  have m0 := h.st.m0
  have m1' := h.st.m1
  have ee := E_ser h.st s0 n rfl rfl e
  obtain ⟨S0, S1⟩ := sumS_le h.st (n + 1)
  set Δ := 3 * zs m σ (n + 1) - (1 + m) * σ with hΔ
  set W := 5 * zs m σ (n + 1) - (1 + m) * σ with hW
  set T := σ / Δ with hT
  set T' := σ / W with hT'
  have Δ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hz
  have W0 : 0 < W := lt_of_lt_of_le (by positivity) hz'
  have T0 : 0 ≤ T := div_nonneg h.st.s0 Δ0.le
  have T0' : 0 ≤ T' := div_nonneg h.st.s0 W0.le
  have T1 : T ≤ t := by
    rw [hT, div_le_iff₀ Δ0]; rw [div_le_iff₀ t0] at hz; linarith only [hz, h.st.x]
  have T1' : T' ≤ t' := by
    rw [hT', div_le_iff₀ W0]; rw [div_le_iff₀ t0'] at hz'; linarith only [hz', h.st.x]
  obtain ⟨b1, b2⟩ := ab_le m0 m1' T0 T1
  have L : LeL [3 * (1 - m + m ^ 2) * T ^ 2, (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3] [X, Y] := ⟨b1.trans hX, b2.trans hY, trivial⟩
  have k1 := hs _ _ L
  have k2 := abs_le.1 (ser_one L hb)
  set β := (1 + m) / 5 with hβ
  obtain ⟨c2, c3, c4, c5⟩ := coef m0 m1' hβ (by positivity : 0 ≤ 5 * T') (by linarith only [T1'] : 5 * T' ≤ 5 * t')
  have L' : LeL [(m - 10 * β ^ 2) * (5 * T') ^ 2, (3 * β * m - 20 * β ^ 3) * (5 * T') ^ 3, (3 * β ^ 2 * m - 15 * β ^ 4) * (5 * T') ^ 4,
      (β ^ 3 * m - 4 * β ^ 5) * (5 * T') ^ 5] [X2, X3, X4, X5] := ⟨c2.trans hX2, c3.trans hX3, c4.trans hX4, c5.trans hX5, trivial⟩
  have k1' := hs' _ _ _ _ L'
  have k2' := itM_le L' 2 0 (l := serD3) (by simp)
  set Pv := itM [3 * (1 - m + m ^ 2) * T ^ 2, (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3] 0 serF3
  set I := ∫ w in (0 : ℝ)..1, w ^ 0 *
    (√(1 - (3 * (1 - m + m ^ 2) * T ^ 2 * (w ^ 2) ^ 2 + (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3 * (w ^ 2) ^ 3)))⁻¹
  set Qv := itM [(m - 10 * β ^ 2) * (5 * T') ^ 2, (3 * β * m - 20 * β ^ 3) * (5 * T') ^ 3, (3 * β ^ 2 * m - 15 * β ^ 4) * (5 * T') ^ 4,
      (β ^ 3 * m - 4 * β ^ 5) * (5 * T') ^ 5] 2 serD3
  have J0 : 0 ≤ ∫ w in (0 : ℝ)..1, w ^ 2 * (√(1 - (-((m - 10 * β ^ 2) * (5 * T') ^ 2 * (w ^ 2) ^ 2 + (3 * β * m - 20 * β ^ 3) * (5 * T') ^ 3 * (w ^ 2) ^ 3 +
        (3 * β ^ 2 * m - 15 * β ^ 4) * (5 * T') ^ 4 * (w ^ 2) ^ 4 + (β ^ 3 * m - 4 * β ^ 5) * (5 * T') ^ 5 * (w ^ 2) ^ 5))))⁻¹ :=
    intervalIntegral.integral_nonneg zero_le_one fun w _ => by positivity
  set J := ∫ w in (0 : ℝ)..1, w ^ 2 * (√(1 - (-((m - 10 * β ^ 2) * (5 * T') ^ 2 * (w ^ 2) ^ 2 + (3 * β * m - 20 * β ^ 3) * (5 * T') ^ 3 * (w ^ 2) ^ 3 +
        (3 * β ^ 2 * m - 15 * β ^ 4) * (5 * T') ^ 4 * (w ^ 2) ^ 4 + (β ^ 3 * m - 4 * β ^ 5) * (5 * T') ^ 5 * (w ^ 2) ^ 5))))⁻¹
  have n5 : (n : ℝ) ≤ 5 := by exact_mod_cast hn
  have R1 : 2 ^ (n + 1) * √3 / √Δ ≤ ρ := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 Δ0)]
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow ρ, Real.sq_sqrt Δ0.le]; exact hR
  have K1 : 2 ^ (n + 1) * (5 * √5) / (W * √W) ≤ κ := by
    have rw0 := Real.sqrt_pos.2 W0
    rw [div_le_iff₀ (mul_pos W0 rw0)]
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow κ, mul_pow W, Real.sq_sqrt W0.le, ← pow_succ]; exact hK
  have E := endF_spec (P := P) (C := C) (n := n + 1) (Pv := Pv) (r := (r.1, r.2.1, r.2.2.1)) H h.hs hC hx (by positivity) (by linarith only [n5]) (by omega) (by omega) hΔ hT (T1.trans t1)
    (fun u fu hu => hP u T ⟨fu, h.fm, h.f1, T0, T1.trans t1, hu, h.em, m0, m1', h.e1⟩) (by linarith only [k2.1]) (by linarith only [k2.2]) rfl (R1.trans ρ1)
  have Q1 : |Qv| ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hb'
    push_cast at this k2'
    refine k2'.trans ?_
    rw [div_le_iff₀ (by norm_num)]; linarith only [this]
  have V := endV_spec (Q := Q) (C5 := C5) (n := n + 1) (Qv := Qv) (I := J) (r := (r.1, r.2.1, r.2.2.1)) H h.hs hC5 hx (by positivity) (by linarith only [n5]) (by omega) (by omega) hW hT'
    (T1'.trans t1') (fun u fu hu => hQ u T' β fu T0' (T1'.trans t1') hu hβ) k1' Q1 rfl K1 κ1
  set R := 2 ^ (n + 1) * √3 / √Δ
  set K := 2 ^ (n + 1) * (5 * √5) / (W * √W)
  have R0 : 0 ≤ R := by positivity
  have K0 : 0 ≤ K := by positivity
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans k1
  have δ0' : 0 ≤ δ' := (abs_nonneg _).trans k1'
  have F1 := one_le_F h.st s0 e
  have a2 := abs_le.1 (k1.trans hδ)
  have c30 : (1 : ℝ) / 2 ^ 30 ≤ 1 / 1000 := by norm_num
  have a4 : R * I ≤ 20 * (1021 / 1000) := mul_le_mul (R1.trans ρ1) (by linarith only [a2.2, k2.2, c30]) (by linarith only [a2.1, k2.1, c30]) (by norm_num)
  have eA : |val (endF P C (r.1, r.2.1, r.2.2.1) s2) - R * I| ≤
      ρ * (1 / 2 ^ 34 * (102 / 100) + δ) := by
    refine (abs_sub_le _ (R * Pv) _).trans ?_
    have a1 : |R * Pv - R * I| ≤ R * δ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg R0, abs_sub_comm]; exact mul_le_mul_of_nonneg_left k1 R0
    have a5 : R * Pv ≤ R * (102 / 100) := mul_le_mul_of_nonneg_left (by linarith only [k2.2]) R0
    have a6 := mul_le_mul_of_nonneg_right R1 (by positivity : 0 ≤ 1 / 2 ^ 34 * (102 / 100) + δ)
    linarith only [E.2, a1, a5, a6]
  have J1 : J ≤ 51 / 100 := by
    have := (abs_le.1 (k1'.trans hδ')).2
    linarith only [this, le_abs_self Qv, Q1, show (1 : ℝ) / 2 ^ 20 ≤ 1 / 100 by norm_num]
  have p6 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
  have eS : |val r.2.2.2 - sumS m σ (n + 1)| ≤ 1 / 2 ^ 32 :=
    HS.err.trans ((mul_le_mul (div_le_div_of_nonneg_right (show 14000 + (n : ℝ) ≤ 2 ^ 14 by norm_num; linarith only [n5]) (by positivity))
      (show sumS m σ (n + 1) ≤ 2 ^ 6 by linarith only [S1, p6]) S0 (by positivity)).trans (by norm_num))
  have eM : |val mf * val s2 - m * σ| ≤ 1 / 2 ^ 39 := by
    rw [h.em, ← mul_sub, abs_mul, abs_of_nonneg m0]
    exact (mul_le_mul m1' (h.hs.err.trans (mul_le_mul_of_nonneg_left h.st.x (by positivity))) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have ms : m * σ ≤ 1 := (mul_le_mul m1' h.st.x h.st.s0 zero_le_one).trans (by norm_num)
  have KJ : K * J ≤ 1 := (mul_le_mul (K1.trans κ1) J1 J0 (by norm_num)).trans (by norm_num)
  have RI0 : 0 ≤ R * I := by linarith only [F1]
  have C1 := comb E.1 V.1 h.fm h.hs.fin HS.fin eA V.2 eS
    (by linarith only [tot, mul_nonneg κ0 δ0', show (46 : ℝ) / 10 ^ 10 ≤ 1 / 2 ^ 20 by norm_num, show (0 : ℝ) ≤ 1 / 2 ^ 36 + 1 / 2 ^ 32 + 1 / 2 ^ 32 + 1 / 2 ^ 36 by positivity])
    (by linarith only [tot, mul_nonneg ρ0 (by positivity : 0 ≤ 1 / 2 ^ 34 * (102 / 100) + δ), show (46 : ℝ) / 10 ^ 10 ≤ 1 / 2 ^ 20 by norm_num, show (0 : ℝ) ≤ 1 / 2 ^ 32 + 1 / 2 ^ 32 + 1 / 2 ^ 36 by positivity])
    eM (mul_nonneg m0 h.st.s0) ms S0 (by linarith only [S1, p6]) (mul_nonneg K0 J0) KJ RI0 (by linarith only [a4])
  have E1 : 1 ≤ R * I - m * σ * (sumS m σ (n + 1) + K * J) := by
    have a := sin_le_incE (m := m) (φ := Real.arcsin √σ) m1' (Real.arcsin_nonneg.2 (Real.sqrt_nonneg _))
    rw [Real.sin_arcsin (by linarith only [Real.sqrt_nonneg σ]) (Real.sqrt_le_one.2 h.st.x), ee] at a
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact a) (Real.sqrt_pos.2 s0)
  have E2 : 0 ≤ m * σ * (sumS m σ (n + 1) + K * J) := mul_nonneg (mul_nonneg m0 h.st.s0) (add_nonneg S0 (mul_nonneg K0 J0))
  rw [key]
  refine ⟨_, ee, C1.1, E1, by linarith only [a4, E2], C1.2.trans ?_⟩
  have := mul_le_mul_of_nonneg_left E1 (by positivity : (0 : ℝ) ≤ 46 / 10 ^ 10)
  linarith only [this, tot]

/-- **The second kind over `sin φ`.** -/
theorem corE_ok (b : Bool) : CorOK incE (corE b) := fun m σ c q s2 mf m1 h s0 => by
  have r3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have r5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have ms : (1 + m) * σ ≤ 2 := (mul_le_mul (by linarith only [h.st.m1] : 1 + m ≤ 2) h.st.x h.st.s0 (by norm_num)).trans (by norm_num)
  have hQ : ∀ (u : Binary64) (T β : ℝ), Fin64 u → 0 ≤ T → T ≤ 26 / 1000 → |val u - T| ≤ 1 / 2 ^ 38 → β = (1 + m) / 5 →
      Fin64 (d3 b u mf) ∧ |val (d3 b u mf) - itM [(m - 10 * β ^ 2) * (5 * T) ^ 2, (3 * β * m - 20 * β ^ 3) * (5 * T) ^ 3,
        (3 * β ^ 2 * m - 15 * β ^ 4) * (5 * T) ^ 4, (β ^ 3 * m - 4 * β ^ 5) * (5 * T) ^ 5] 2 serD3| ≤ 1 / 2 ^ 38 :=
    fun u T β fu T0 T1 hu hβ => d3_spec b fu h.fm T0 T1 hu h.em h.st.m0 h.st.m1 hβ
  unfold corE
  split_ifs with hq
  · have z := z_ge6 h.st h.q0
    have w : 638 / 10 ≤ 5 * zs m σ 6 - (1 + m) * σ := by linarith only [z, ms]
    have w3 := pow_le_pow_left₀ (by norm_num) w 3
    refine arm h s0 (n := 5) (t := 1 / (3748 / 100)) (t' := 1 / (638 / 10)) (ρ := 20) (κ := 3 / 2) (X := 43 / 20000) (Y := 39 / 1000000) le_rfl
      (c3_ap (Q := 3900231685776981 / 35184372088832) (by decide +kernel) (by norm_num) le_rfl)
      (c5_ap (Q := 3146985909450985 / 4398046511104) (by decide +kernel) (by norm_num) le_rfl)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by rw [one_div_one_div]; exact w) (by norm_num) le_rfl ?_ (by norm_num) le_rfl ?_
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun a b L => serF3s_err L) (fun a b c d L => serD3s_err L)
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (fun u T hu => p3_spec b hu) hQ
    · rw [one_div_one_div]; linarith only [z, ms]
    · rw [mul_pow, r3]; norm_num; linarith only [z, ms]
    · rw [mul_pow, mul_pow 5, r5]; norm_num at w3 ⊢; linarith only [w3]
  · have q5 : 499 / 10000 ≤ 1 - m * σ := by
      obtain ⟨f5, e5⟩ := of_decodes (w := 0x3fa999999999999a) (q := 3602879701896397 / 72057594037927936) (by decide +kernel)
      have a := not_lt.1 (mt (lt_iff h.hq.fin f5).2 hq)
      rw [e5] at a
      push_cast at a
      have b := (abs_le.1 h.hq.err).2
      have : (8192 : ℝ) / 2 ^ 52 * (1 - m * σ) ≤ 1 / 2 ^ 20 * 1 := mul_le_mul (by norm_num)
        (by linarith only [mul_nonneg h.st.m0 h.st.s0]) h.hq.nn (by positivity)
      linarith only [a, b, this]
    have z := z_ge3 h.st q5
    have w : 3875 / 100 ≤ 5 * zs m σ 3 - (1 + m) * σ := by linarith only [z, ms]
    have w3 := pow_le_pow_left₀ (by norm_num) w 3
    refine arm h s0 (n := 2) (t := 1 / (2245 / 100)) (t' := 1 / (3875 / 100)) (ρ := 3) (κ := 38 / 100) (X := 47 / 5000) (Y := 177 / 500000) (by norm_num)
      (c3_ap (Q := 3900231685776981 / 281474976710656) (by decide +kernel) (by norm_num) (by norm_num))
      (c5_ap (Q := 3146985909450985 / 35184372088832) (by decide +kernel) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by rw [one_div_one_div]; exact w) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun a b L => serF3_err L) (fun a b c d L => serD3_err L)
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (fun u T hu => p3_spec b hu) hQ
    · rw [one_div_one_div]; linarith only [z, ms]
    · rw [mul_pow, r3]; norm_num; linarith only [z, ms]
    · rw [mul_pow, mul_pow 5, r5]; norm_num at w3 ⊢; linarith only [w3]

end Mathri.Special.Ellint2.F32
