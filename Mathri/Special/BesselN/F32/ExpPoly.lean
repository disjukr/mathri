/-
The polynomial of the program below the transition region against that of `Mathri.Special.BesselN.ExpRelJ` and `ExpRelY` (`pJ_ok`, `pY_ok`):
the errors of the tables (`ExpTabCert`), of the evaluation (`e2_ok`) and of the arguments.
-/
module

public import Mathri.Special.BesselN.F32.ExpCell
public import Mathri.Special.BesselN.F32.OscRel
public import Mathri.Special.BesselN.ExpData
public import Mathri.Special.BesselN.ExpRelY
public import Mathri.Special.BesselN.F32.OscPQ
import Mathri.Special.BesselN.F32.ExpTabCert
import Mathri.Special.BesselN.F32.OscArg
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 Mathri.Special.RiemannZeta
open FloatLib.Floats
open Mathri.Tgamma (wMagic)

set_option exponentiation.threshold 2000

/-! ## A box -/

/-- The numbers of a box fit: the place is `t = nc·s³·g - 1/2 - i`, `b = N·s³·g - k`, `a = 16·ω/p`, `u = ω·g`, and `ω ≤ q·p/512` there. -/
def fitOK (X : EBox) (N k p i nc : ℤ) : Bool :=
  let z := 2 * X.t₀ + X.Tt * (1 + 2 * i)
  decide (0 < X.Tt ∧ 0 < X.Tb ∧ 0 < X.Tu ∧ 0 < X.t₁ ∧ 0 < X.q ∧ 0 < p ∧ 0 < nc ∧ 0 ≤ z ∧
    2 * X.b₀ * X.Tt * nc = X.Tb * (N * z - 2 * k * X.Tt * nc) ∧ X.b₁ * X.Tt * nc = X.Tb * N * X.t₁ ∧
    X.c₀ * 1024 * X.Tt * nc * 5043 ^ 3 = X.Tu * X.q * p * 3200 ^ 3 * z ∧ X.c₁ * 512 * X.Tt * nc * 5043 ^ 3 = X.Tu * X.q * p * 3200 ^ 3 * X.t₁ ∧
    (512 ≤ X.q * p ∨ 512 ^ 3 * 5043 ^ 6 * (2 * X.Tt * nc) ^ 2 ≤ (X.q * p) ^ 3 * 256 * 3200 ^ 6 * z ^ 2))

theorem box_ok {X : EBox} {N k p i nc : ℤ} {α β e : ℤ} {m mz n₁ m₁ A B : ℕ} {ws : List (List ℕ)} {Z : List (List ℤ)}
    (h : eBoxOK X α β e m mz n₁ m₁ A B ws Z = true) (hf : fitOK X N k p i nc = true) {n x : ℝ} (hn : 16 ≤ n) (hx : 0 < x) (hx1 : x < n)
    {t : ℝ} (ht : t = nc * (s3 * gE n x) - 1 / 2 - i) (t0 : (X.t₀ : ℝ) ≤ X.Tt * t) (t1 : (X.Tt : ℝ) * t ≤ X.t₀ + X.t₁) :
    1000 * 2 ^ 40 * |1 / rE n x * (tv (1 / rE n x) t ws - wC N k p Z n x)| ≤ e * (α * (1 / rE n x) + β) := by
  simp only [fitOK, decide_eq_true_eq] at hf
  obtain ⟨T0, Tb0, U0, d0, q0, p0, nc0, z0, eb0, eb1, ec0, ec1, hw⟩ := hf
  have r0 := rE_pos hx hx1
  have g0 := gE_pos hx hx1
  have w0 := wE_pos hx hx1
  have T0 : (0 : ℝ) < X.Tt := by exact_mod_cast T0
  have Tb0 : (0 : ℝ) < X.Tb := by exact_mod_cast Tb0
  have U0 : (0 : ℝ) < X.Tu := by exact_mod_cast U0
  have d0 : (0 : ℝ) < X.t₁ := by exact_mod_cast d0
  have q0 : (0 : ℝ) < X.q := by exact_mod_cast q0
  have p0 : (0 : ℝ) < p := by exact_mod_cast p0
  have nc0 : (0 : ℝ) < nc := by exact_mod_cast nc0
  have z0 : (0 : ℝ) ≤ 2 * X.t₀ + X.Tt * (1 + 2 * i) := by exact_mod_cast z0
  have eb0 : (2 : ℝ) * X.b₀ * X.Tt * nc = X.Tb * (N * (2 * X.t₀ + X.Tt * (1 + 2 * i)) - 2 * k * X.Tt * nc) := by exact_mod_cast eb0
  have eb1 : (X.b₁ : ℝ) * X.Tt * nc = X.Tb * N * X.t₁ := by exact_mod_cast eb1
  have ec0 : (X.c₀ : ℝ) * 1024 * X.Tt * nc * 5043 ^ 3 = X.Tu * X.q * p * 3200 ^ 3 * (2 * X.t₀ + X.Tt * (1 + 2 * i)) := by exact_mod_cast ec0
  have ec1 : (X.c₁ : ℝ) * 512 * X.Tt * nc * 5043 ^ 3 = X.Tu * X.q * p * 3200 ^ 3 * X.t₁ := by exact_mod_cast ec1
  set ω := wE n x with hω
  set g := gE n x with hg
  have eu : 1 / rE n x = ω * g := by
    have := wgr hx hx1
    rw [← hω, ← hg] at this
    rw [div_eq_iff r0.ne', this]
  -- the bound of ω
  have w1 : 512 * ω ≤ X.q * p := by
    rcases hw with h | h
    · have h : (512 : ℝ) ≤ X.q * p := by exact_mod_cast h
      linarith only [h, wE_lt hx hx1, hω]
    · have h : (512 : ℝ) ^ 3 * 5043 ^ 6 * (2 * X.Tt * nc) ^ 2 ≤ (X.q * p) ^ 3 * 256 * 3200 ^ 6 * (2 * X.t₀ + X.Tt * (1 + 2 * i)) ^ 2 := by
        exact_mod_cast h
      by_contra c
      have c := not_le.1 c
      have e1 : ω ^ 3 * g ^ 2 * n ^ 2 = 1 := by
        have a : g * rE n x ^ 3 = n ^ 2 := by rw [hg, gE]; field_simp
        calc _ = (ω * g * rE n x) ^ 3 := by rw [← a]; ring
          _ = 1 := by rw [wgr hx hx1, one_pow]
      have a1 := pow_lt_pow_left₀ c (by positivity) (by norm_num : 3 ≠ 0)
      have z1 : 2 * X.t₀ + X.Tt * (1 + 2 * i) ≤ 2 * X.Tt * nc * (s3 * g) := by
        rw [ht] at t0; linarith only [t0]
      have a2 := pow_le_pow_left₀ z0 z1 2
      have z2 : 0 < 2 * X.Tt * nc * (s3 * g) := by have := s3_pos; positivity
      have a3 := pow_le_pow_left₀ (by norm_num) hn 2
      have a4 : (X.q * p : ℝ) ^ 3 * (2 * X.Tt * nc * (s3 * g)) ^ 2 < (512 * ω) ^ 3 * (2 * X.Tt * nc * (s3 * g)) ^ 2 :=
        mul_lt_mul_of_pos_right a1 (by positivity)
      have a5 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ (X.q * p : ℝ) ^ 3 * (256 * 3200 ^ 6))
      have a6 := mul_lt_mul_of_pos_right a4 (by positivity : (0 : ℝ) < 256 * 3200 ^ 6)
      have a7 : (512 * ω) ^ 3 * (2 * X.Tt * nc * (s3 * g)) ^ 2 * (256 * 3200 ^ 6) * n ^ 2 =
          512 ^ 3 * 5043 ^ 6 * (2 * X.Tt * nc) ^ 2 * 256 := by
        rw [s3]; linear_combination 512 ^ 3 * 5043 ^ 6 * (2 * X.Tt * nc) ^ 2 * 256 * e1
      have a8 : (512 * ω) ^ 3 * (2 * X.Tt * nc * (s3 * g)) ^ 2 * (256 * 3200 ^ 6) * 256 ≤
          (512 * ω) ^ 3 * (2 * X.Tt * nc * (s3 * g)) ^ 2 * (256 * 3200 ^ 6) * n ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [a3]) (by positivity)
      linarith only [h, a5, a6, a7, a8]
  -- the point of the box
  have key := (eBoxOK_spec h).2 (512 * ω / (X.q * p)) ((X.Tt * t - X.t₀) / X.t₁) (by positivity)
    (by rw [div_le_one (by positivity)]; exact w1) (div_nonneg (by linarith only [t0]) d0.le)
    (by rw [div_le_one d0]; linarith only [t1])
  set y := (X.Tt * t - X.t₀) / X.t₁ with hy
  have ey : X.t₁ * y = X.Tt * t - X.t₀ := by rw [hy]; field_simp
  have et : (X.t₀ + X.t₁ * y) / X.Tt = t := by rw [ey]; field_simp; ring
  have ea : (X.q : ℝ) * (512 * ω / (X.q * p)) / 32 = aC p n x := by rw [aC, ← hω]; field_simp; ring
  have eb : (X.b₀ + X.b₁ * y) / X.Tb = bC N k n x := by
    rw [bC, ← hg, div_eq_iff Tb0.ne']
    refine mul_left_cancel₀ (show (2 * X.Tt * nc : ℝ) ≠ 0 by positivity) ?_
    rw [ht] at ey
    linear_combination eb0 + 2 * y * eb1 + 2 * X.Tb * N * ey
  have ec : 512 * ω / (X.q * p) * (X.c₀ + X.c₁ * y) / X.Tu = 1 / rE n x := by
    rw [eu, div_eq_iff U0.ne', div_mul_eq_mul_div, div_eq_iff (by positivity)]
    refine mul_left_cancel₀ (show (2 * X.Tt * nc * 5043 ^ 3 : ℝ) ≠ 0 by positivity) ?_
    rw [ht, s3] at ey
    linear_combination ω * ec0 + 2 * ω * y * ec1 + 2 * ω * X.Tu * X.q * p * 3200 ^ 3 * ey
  simp only [et, ea, eb, ec] at key
  exact key

/-! ## The arguments -/

/-- The polynomial of the words does not change much with its arguments. -/
def dOK (ws : List (List ℕ)) : Bool :=
  force2 (ws.map fun r => r.map (wz 120)) fun N => (List.zipWith intsE ws N).all id && decide (dls N ≤ 2 ^ 131)

theorem tv_lip {ws : List (List ℕ)} (h : dOK ws = true) {u t u' t' d : ℝ} (hu : |u| ≤ 1) (ht : |t| ≤ 1) (hu' : |u'| ≤ 1) (ht' : |t'| ≤ 1)
    (h1 : |u - u'| ≤ d) (h2 : |t - t'| ≤ d) : |tv u t ws - tv u' t' ws| ≤ d * 2 ^ 11 := by
  rw [dOK, force2_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h, hd⟩ := h
  have lN : ws.length = (ws.map fun r => r.map (wz 120)).length := by simp
  have e := ev2_lip hu ht hu' ht' h1 h2 (ws.map fun r => r.map (wz 120))
  rw [← (tv_evE u t _ _ h lN).1, ← (tv_evE u' t' _ _ h lN).1, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at e
  have hd' : ((dls (ws.map fun r => r.map (wz 120)) : ℕ) : ℝ) ≤ (2 ^ 131 : ℕ) := by exact_mod_cast hd
  have := mul_le_mul_of_nonneg_left hd' ((abs_nonneg _).trans h1)
  push_cast at this
  refine le_of_mul_le_mul_left (e.trans (this.trans (le_of_eq (by ring)))) (by positivity : (0 : ℝ) < 2 ^ 120)

private theorem half_tie : ExecFloat.Binary.toNatBits (f64w 0xbfe0000000000000 + f64w wMagic) = wMagic := by decide +kernel

private theorem wh : Fin64 (f64w 0xbfe0000000000000) ∧ val (f64w 0xbfe0000000000000) = -1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- A bound of `|Σ M_ij·a^i·b^j|` for `|a| ≤ 1/8`, `|b| ≤ 1`. -/
def s8 : List (List ℤ) → ℕ
  | [] => 0
  | r :: M => ls [r] + (s8 M / 8 + 1)

theorem s8_le {a b : ℝ} (ha : |a| ≤ 1 / 8) (hb : |b| ≤ 1) : ∀ M : List (List ℤ), |ev2 a b M| ≤ s8 M
  | [] => by simp [ev2, s8]
  | r :: M => by
    have h := s8_le ha hb M
    have e := ev2_le (ha.trans (by norm_num)) hb [r]
    rw [ev2, ev2, mul_zero, add_zero] at e
    have d : (s8 M : ℝ) ≤ 8 * ((s8 M / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s8 M ≤ 8 * (s8 M / 8 + 1))
    have m := mul_le_mul ha h (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at m
    have t := abs_add_le (ev1 b r) (a * ev2 a b M)
    rw [ev2, s8, Nat.cast_add]
    linarith only [t, m, d, e]

/-- The polynomial of the words is near 1. -/
def neOK (ws : List (List ℕ)) : Bool :=
  force2 (ws.map fun r => r.map (wz 120)) fun N => (List.zipWith intsE ws N).all id && decide (s8 (ad2 1 [[-2 ^ 120]] N) ≤ 2 ^ 118)

theorem ne_ok {ws : List (List ℕ)} (h : neOK ws = true) {u t : ℝ} (hu : |u| ≤ 1 / 8) (ht : |t| ≤ 1) : |tv u t ws - 1| ≤ 1 / 4 := by
  rw [neOK, force2_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h, hd⟩ := h
  have e := s8_le hu ht (ad2 1 [[-2 ^ 120]] (ws.map fun r => r.map (wz 120)))
  rw [ad2_ev, ← (tv_evE u t _ _ h (by simp)).1] at e
  have hd' : ((s8 (ad2 1 [[-2 ^ 120]] (ws.map fun r => r.map (wz 120))) : ℕ) : ℝ) ≤ (2 ^ 118 : ℕ) := by exact_mod_cast hd
  simp only [ev2, ev1] at e
  push_cast at e hd'
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (e.trans (hd'.trans (le_of_eq (by norm_num))))) (by positivity : (0 : ℝ) < 2 ^ 120)
  rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120), ← abs_mul]
  exact congrArg abs (by rw [abs_of_pos (by positivity)]; ring)

/-- The nearest integer `i` of `a`, `-1/2 ≤ a < 15/2`, in the low bits, and `a - i`. -/
theorem rint8 {a : Binary64} (fa : Fin64 a) (h0 : -1 / 2 ≤ val a) (h1 : val a < 15 / 2) :
    ∃ i < 8, |val a - (i : ℕ)| ≤ 1 / 2 ∧ (24#32 * ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mgF a))).setWidth 32 &&& 7#32)).toNat = 24 * i ∧
      Fin64 (a - (mgF a - f64w wMagic)) ∧ val (a - (mgF a - f64w wMagic)) = val a - (i : ℕ) := by
  obtain ⟨M, m1, f1, v1, f2, v2⟩ := Mathri.Tgamma.tg_rint fa (abs_le.2 ⟨by linarith only [h0], by linarith only [h1]⟩)
  obtain ⟨f3, v3⟩ := Mathri.Tgamma.sub_rint_exact fa f2 v2 m1
  obtain ⟨m2, m3⟩ := abs_le.1 m1
  have M8 : M < 8 := by
    by_contra hc
    have : (8 : ℝ) ≤ M := by exact_mod_cast not_lt.1 hc
    linarith only [this, m2, h1]
  have M0 : 0 ≤ M := by
    by_contra hc
    have hM : (M : ℝ) ≤ -1 := by exact_mod_cast (show M ≤ -1 by omega)
    have e : val a = val (f64w 0xbfe0000000000000) := by rw [wh.2]; linarith only [hM, m3, h0]
    obtain ⟨fC, vC⟩ := of_decodes (w := wMagic) (q := 6755399441055744) (by decide +kernel)
    have f3 : Fin64 (f64w 0xbfe0000000000000 + f64w wMagic) := add_fin wh.1 fC (by
      rw [wh.2, f64w, vC]; norm_num)
    have v3 : val (f64w 0xbfe0000000000000 + f64w wMagic) = 6755399441055744 := by
      have h := ExecFloat.Binary.ofNatBits_toNatBits (f64w 0xbfe0000000000000 + f64w wMagic)
      rw [half_tie] at h
      rw [← h, vC]; norm_num
    rw [add_val f1, e, ← add_val f3, v3] at v1
    linarith only [v1, hM]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, M = i := ⟨M.toNat, by omega⟩
  have i8 : i < 8 := by omega
  refine ⟨i, i8, by exact_mod_cast m1, ?_, f3, by rw [show mgF a = a + f64w wMagic from rfl, v3]; push_cast; ring⟩
  have b := toNatBits_int (a + f64w wMagic) f1 (i + 6755399441055744) (by rw [v1]; push_cast; ring) (by omega) (by omega)
  have w : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mgF a))).setWidth 32 = BitVec.ofNat 32 i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, mgF]
    omega
  rw [w]
  clear * - i8
  interval_cases i <;> rfl

/-- `C·g - 1/2`, `C` the word of `c·s³`. -/
private theorem arg_ok (fma : Bool) {w : ℕ} {c : ℝ} (c0 : 1 ≤ c) (c8 : c ≤ 8) (fw : Fin64 (f64w w)) (ew : |val (f64w w) - c * s3| ≤ 1 / 2 ^ 48)
    {g : Binary64} {G : ℝ} (fg : Fin64 g) (hg : Rl (val g) G 16) (G0 : 0 < G) (G1 : s3 * G ≤ 99 / 100) :
    let a := maM .nearest fma g (f64w w) (f64w 0xbfe0000000000000)
    Fin64 a ∧ |val a - (c * (s3 * G) - 1 / 2)| ≤ 1 / 2 ^ 45 ∧ -1 / 2 ≤ val a := by
  intro a
  have s0 : 3913 / 1000 ≤ s3 ∧ s3 ≤ 3914 / 1000 := by rw [s3]; constructor <;> norm_num
  have G2 : G ≤ 254 / 1000 := by
    have := mul_le_mul_of_nonneg_right s0.1 G0.le
    linarith only [this, G1]
  rw [Rl, abs_of_pos G0] at hg
  have g1 := abs_le.1 hg
  have g0 : 0 ≤ val g := by norm_num at g1; linarith only [g1.1, G0]
  have g2 : val g ≤ 255 / 1000 := by norm_num at g1; linarith only [g1.2, G2]
  have w1 := abs_le.1 ew
  have cs : c * s3 ≤ 8 * (3914 / 1000) := mul_le_mul c8 s0.2 (by linarith only [s0.1]) (by norm_num)
  have cs0 : 1 * (3913 / 1000) ≤ c * s3 := mul_le_mul c0 s0.1 (by norm_num) (by linarith only [c0])
  have w0 : 0 ≤ val (f64w w) := by norm_num at w1; linarith only [w1.1, cs0]
  have w2 : val (f64w w) ≤ 32 := by norm_num at w1; linarith only [w1.2, cs]
  have p0 : 0 ≤ val g * val (f64w w) := mul_nonneg g0 w0
  have p1 : val g * val (f64w w) ≤ 255 / 1000 * 32 := mul_le_mul g2 w2 w0 (by norm_num)
  obtain ⟨fa, ea⟩ := ma_ok fma fg fw wh.1 (M := 9) (by rw [wh.2, abs_of_nonneg p0]; norm_num; linarith only [p1]) (by norm_num)
  refine ⟨fa, ?_, ?_⟩
  · have e : val g * val (f64w w) - c * (s3 * G) = val g * (val (f64w w) - c * s3) + (val g - G) * (c * s3) := by ring
    have m1 : |val g * (val (f64w w) - c * s3)| ≤ 255 / 1000 * (1 / 2 ^ 48) := by
      rw [abs_mul, abs_of_nonneg g0]; exact mul_le_mul g2 ew (abs_nonneg _) (by norm_num)
    have m2 : |(val g - G) * (c * s3)| ≤ 16 / 2 ^ 53 * (254 / 1000) * 32 := by
      rw [abs_mul, abs_of_nonneg (by linarith only [cs0] : 0 ≤ c * s3)]
      exact mul_le_mul (hg.trans (mul_le_mul_of_nonneg_left G2 (by norm_num))) (by linarith only [cs]) (by linarith only [cs0]) (by norm_num)
    have m3 := (abs_add_le _ _).trans (add_le_add m1 m2)
    rw [← e] at m3
    rw [wh.2] at ea
    rw [abs_le] at ea m3 ⊢
    change _ ∧ val (maM .nearest fma g (f64w w) (f64w 0xbfe0000000000000)) - _ ≤ _
    norm_num at ea m3 ⊢
    constructor <;> linarith only [ea.1, ea.2, m3.1, m3.2]
  · have o1 : OnGrid (-1 / 2) := ⟨-1, -1, by norm_num, by norm_num, by norm_num⟩
    cases fma
    · have f1 : Fin64 (g * f64w w) := mul_fin fg fw (big64 (by rw [abs_of_nonneg p0]; linarith only [p1]))
      have b0 : 0 ≤ val (g * f64w w) := by rw [mul_val f1]; exact rn_ge onGrid_zero p0
      have e : val a = _ := add_val (a := g * f64w w) (b := f64w 0xbfe0000000000000) fa
      rw [e, wh.2]
      exact rn_ge o1 (by linarith only [b0])
    · have e : val a = _ := fma_val (a := g) (b := f64w w) (c := f64w 0xbfe0000000000000) fa
      rw [e, wh.2]
      exact rn_ge o1 (by linarith only [p0])

private theorem cY8 : Fin64 (f64w 0x403f4fcd08387df6) ∧ |val (f64w 0x403f4fcd08387df6) - 8 * s3| ≤ 1 / 2 ^ 48 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x403f4fcd08387df6) (q := 0x1f4fcd08387df6 / 2 ^ 48) (by decide +kernel)
  exact ⟨f, by rw [f64w, v, s3, abs_le]; constructor <;> norm_num⟩

private theorem cJ1 : Fin64 (f64w 0x400f4fcd08387df6) ∧ |val (f64w 0x400f4fcd08387df6) - 1 * s3| ≤ 1 / 2 ^ 48 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x400f4fcd08387df6) (q := 0x1f4fcd08387df6 / 2 ^ 51) (by decide +kernel)
  exact ⟨f, by rw [f64w, v, s3, abs_le]; constructor <;> norm_num⟩

private theorem near1 {P V : ℝ} (h : |P - V| ≤ 1 / 2 ^ 31) (h1 : |V - 1| ≤ 1 / 4) : |P - 1| ≤ 3 / 10 := by
  rw [abs_le] at h h1 ⊢; norm_num at h; constructor <;> linarith only [h.1, h.2, h1.1, h1.2]

private theorem u_ok {v U : ℝ} (h : Rl v U 4) (U0 : 0 < U) (U1 : U ≤ 1 / 9) : |v - U| ≤ 1 / 2 ^ 45 ∧ |v| ≤ 1 / 8 := by
  rw [Rl, abs_of_pos U0] at h
  have h' : |v - U| ≤ 1 / 2 ^ 45 := by norm_num at h ⊢; linarith only [h, U1]
  refine ⟨h', ?_⟩
  rw [abs_le] at h' ⊢; norm_num at h'; constructor <;> linarith only [h'.1, h'.2, U0, U1]

/-- From the certificate at the exact arguments to the computed value. -/
private theorem fin_ok {P W U T U' T' α β : ℝ} {ws : List (List ℕ)} (hd : dOK ws = true) (hP : |P - tv U' T' ws| ≤ 1 / 2 ^ 31)
    (hU : |U'| ≤ 1) (hT : |T'| ≤ 1) (U0 : 0 < U) (U1 : U ≤ 1) (T1 : |T| ≤ 1) (d1 : |U' - U| ≤ 1 / 2 ^ 45) (d2 : |T' - T| ≤ 1 / 2 ^ 45)
    (h : 1000 * 2 ^ 40 * |U * (tv U T ws - W)| ≤ 4700 * (α * U + β)) :
    |P - W| ≤ (4700 / 1000 * α + 1024 + 4700 / 1000 * β / U) / 2 ^ 40 := by
  have l := tv_lip hd hU hT (by rwa [abs_of_pos U0]) T1 d1 d2
  rw [abs_mul, abs_of_pos U0] at h
  have k : |tv U T ws - W| ≤ (4700 / 1000 * α + 4700 / 1000 * β / U) / 2 ^ 40 := by
    rw [show (4700 / 1000 * α + 4700 / 1000 * β / U) / 2 ^ 40 = 4700 * (α * U + β) / (1000 * 2 ^ 40) / U by field_simp, le_div_iff₀ U0,
      le_div_iff₀ (by norm_num)]
    linarith only [h]
  have t := abs_add_three (P - tv U' T' ws) (tv U' T' ws - tv U T ws) (tv U T ws - W)
  rw [show P - tv U' T' ws + (tv U' T' ws - tv U T ws) + (tv U T ws - W) = P - W by ring] at t
  norm_num at l hP k ⊢; linarith only [t, l, hP, k]

/-- **`P` for `J_n`.** -/
theorem pJ_ok (fma : Bool) {u g : Binary64} {n x : ℝ} (hn : 16 ≤ n) (hx : 0 < x) (hx1 : x < n) (fu : Fin64 u) (fg : Fin64 g)
    (hu : Rl (val u) (1 / rE n x) 4) (hg : Rl (val g) (gE n x) 16) (hr : 9 ≤ rE n x) (hs : s3 * gE n x ≤ 99 / 100) :
    Fin64 (eP fma false u g) ∧ |val (eP fma false u g) - 1| ≤ 3 / 10 ∧
      |val (eP fma false u g) - wC 1 0 16 eJ0 n x| ≤ (5540 + 9015 * rE n x) / 2 ^ 40 := by
  obtain ⟨fa, ea, a0⟩ := arg_ok fma le_rfl (by norm_num) cJ1.1 cJ1.2 fg hg (gE_pos hx hx1) hs
  have r0 := rE_pos hx hx1
  have g0 := gE_pos hx hx1
  have z0 : 0 ≤ s3 * gE n x := mul_nonneg (by rw [s3]; norm_num) g0.le
  have U0 : 0 < 1 / rE n x := by positivity
  have U1 : 1 / rE n x ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hr
  obtain ⟨eu, u8⟩ := u_ok hu U0 U1
  have u1 := u8.trans (by norm_num : (1 : ℝ) / 8 ≤ 1)
  have a1 := abs_le.1 ea
  set a := maM .nearest fma g (f64w 0x400f4fcd08387df6) (f64w 0xbfe0000000000000) with ha
  have ta : |val a| ≤ 1 := by rw [abs_le]; norm_num at a1; constructor <;> linarith only [a0, a1.2, hs]
  obtain ⟨f, e⟩ := e2_ok fma (k := 2) (by norm_num) (R := wJ) (by decide) (eBoxOK_spec ExpTabCert.j0).1 (by decide) fu u1 fa ta
  have hT : |1 * (s3 * gE n x) - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [z0, hs]
  have eP' : eP fma false u g = e2F fma 2 (wJ.map fls) u a := by simp only [eP, Bool.false_eq_true, ite_false, rJ_eq, ha]
  rw [eP']
  refine ⟨f, near1 e (ne_ok (by decide +kernel) u8 ta), ?_⟩
  have go : 1000 * 2 ^ 40 * |1 / rE n x * (tv (1 / rE n x) (1 * (s3 * gE n x) - 1 / 2) wJ - wC 1 0 16 eJ0 n x)| ≤
      4700 * ((959 : ℤ) * (1 / rE n x) + (1918 : ℤ)) := by
    rcases le_total (s3 * gE n x) (1 / 2) with c | c
    · exact_mod_cast box_ok (N := 1) (k := 0) (p := 16) (i := 0) (nc := 1) ExpTabCert.j0 (by decide +kernel) hn hx hx1
        (t := 1 * (s3 * gE n x) - 1 / 2) (by push_cast; ring) (by push_cast; linarith only [z0]) (by push_cast; linarith only [c])
    · exact_mod_cast box_ok (N := 1) (k := 0) (p := 16) (i := 0) (nc := 1) ExpTabCert.j1 (by decide +kernel) hn hx hx1
        (t := 1 * (s3 * gE n x) - 1 / 2) (by push_cast; ring) (by push_cast; linarith only [c]) (by push_cast; linarith only [hs])
  refine (fin_ok (ws := wJ) (by decide +kernel) e u1 ta U0 (by linarith only [U1]) hT eu ea go).trans ?_
  push_cast
  rw [div_div_eq_mul_div, div_one]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith only [r0]

private theorem wY_ok : ∀ i < 8, dOK (wY i) = true ∧ (wY i).length ≤ 2 ^ 3 ∧ (∀ r ∈ wY i, r.length ≤ 8) ∧
    neOK (wY i) = true := by decide +kernel

/-- One box of a cell. -/
private theorem y_go {X : EBox} {k p : ℤ} {i : ℕ} {m mz n₁ m₁ A B : ℕ} {Z : List (List ℤ)}
    (h : eBoxOK X 999 1598 4700 m mz n₁ m₁ A B (wY i) Z = true) (hf : fitOK X 3 k p i 8 = true) {n x : ℝ} (hn : 16 ≤ n) (hx : 0 < x)
    (hx1 : x < n) (t0 : (X.t₀ : ℝ) ≤ X.Tt * (8 * (s3 * gE n x) - 1 / 2 - i)) (t1 : (X.Tt : ℝ) * (8 * (s3 * gE n x) - 1 / 2 - i) ≤ X.t₀ + X.t₁) :
    1000 * 2 ^ 40 * |1 / rE n x * (tv (1 / rE n x) (8 * (s3 * gE n x) - 1 / 2 - i) (wY i) - wC 3 k p Z n x)| ≤
      4700 * (999 * (1 / rE n x) + 1598) := by
  exact_mod_cast box_ok (i := i) (nc := 8) h hf hn hx hx1 (t := 8 * (s3 * gE n x) - 1 / 2 - i) (by push_cast; ring) t0 t1

/-- The certificates of the cells. -/
private theorem y_cells {n x : ℝ} (hn : 16 ≤ n) (hx : 0 < x) (hx1 : x < n) (hs : s3 * gE n x ≤ 99 / 100) : ∀ i < 8,
    -(1 / 2) - 1 / 128 ≤ 8 * (s3 * gE n x) - 1 / 2 - (i : ℕ) → 8 * (s3 * gE n x) - 1 / 2 - (i : ℕ) ≤ 1 / 2 + 1 / 128 →
    ∃ k : ℕ, k < 3 ∧ (k : ℝ) ≤ 3 * s3 * gE n x ∧ 3 * s3 * gE n x ≤ k + 1 ∧
      1000 * 2 ^ 40 * |1 / rE n x * (tv (1 / rE n x) (8 * (s3 * gE n x) - 1 / 2 - (i : ℕ)) (wY i) - wC 3 k (pY k) (eY k) n x)| ≤
        4700 * (999 * (1 / rE n x) + 1598) := by
  have z0 : 0 ≤ s3 * gE n x := mul_nonneg (by rw [s3]; norm_num) (gE_pos hx hx1).le
  intro i hi t0 t1
  interval_cases i <;> push_cast at t0 t1
  · exact ⟨0, by norm_num, by push_cast; linarith only [z0], by push_cast; linarith only [t1],
      y_go ExpTabCert.y0 (by decide +kernel) hn hx hx1 (by push_cast; linarith only [z0]) (by push_cast; linarith only [t1])⟩
  · exact ⟨0, by norm_num, by push_cast; linarith only [z0], by push_cast; linarith only [t1],
      y_go ExpTabCert.y1 (by decide +kernel) hn hx hx1 (by push_cast; linarith only [t0]) (by push_cast; linarith only [t1])⟩
  · rcases le_total (3 * (s3 * gE n x)) 1 with c | c
    · exact ⟨0, by norm_num, by push_cast; linarith only [z0], by push_cast; linarith only [c],
        y_go ExpTabCert.y2a (by decide +kernel) hn hx hx1 (by push_cast; linarith only [t0]) (by push_cast; linarith only [c])⟩
    · exact ⟨1, by norm_num, by push_cast; linarith only [c], by push_cast; linarith only [t1],
        y_go ExpTabCert.y2b (by decide +kernel) hn hx hx1 (by push_cast; linarith only [c]) (by push_cast; linarith only [t1])⟩
  · exact ⟨1, by norm_num, by push_cast; linarith only [t0], by push_cast; linarith only [t1],
      y_go ExpTabCert.y3 (by decide +kernel) hn hx hx1 (by push_cast; linarith only [t0]) (by push_cast; linarith only [t1])⟩
  · exact ⟨1, by norm_num, by push_cast; linarith only [t0], by push_cast; linarith only [t1],
      y_go ExpTabCert.y4 (by decide +kernel) hn hx hx1 (by push_cast; linarith only [t0]) (by push_cast; linarith only [t1])⟩
  · rcases le_total (3 * (s3 * gE n x)) 2 with c | c
    · exact ⟨1, by norm_num, by push_cast; linarith only [t0], by push_cast; linarith only [c],
        y_go ExpTabCert.y5a (by decide +kernel) hn hx hx1 (by push_cast; linarith only [t0]) (by push_cast; linarith only [c])⟩
    · exact ⟨2, by norm_num, by push_cast; linarith only [c], by push_cast; linarith only [t1],
        y_go ExpTabCert.y5b (by decide +kernel) hn hx hx1 (by push_cast; linarith only [c]) (by push_cast; linarith only [t1])⟩
  · exact ⟨2, by norm_num, by push_cast; linarith only [t0], by push_cast; linarith only [t1],
      y_go ExpTabCert.y6 (by decide +kernel) hn hx hx1 (by push_cast; linarith only [t0]) (by push_cast; linarith only [t1])⟩
  · exact ⟨2, by norm_num, by push_cast; linarith only [t0], by push_cast; linarith only [hs],
      y_go ExpTabCert.y7 (by decide +kernel) hn hx hx1 (by push_cast; linarith only [t0]) (by push_cast; linarith only [hs])⟩

private theorem y_wsOK : ∀ i < 8, ∀ r ∈ wY i, (∀ c ∈ fls r, Fin64 c) ∧ absF (fls r) ≤ 2 ^ 10 := by
  intro i hi
  interval_cases i
  exacts [(eBoxOK_spec ExpTabCert.y0).1, (eBoxOK_spec ExpTabCert.y1).1, (eBoxOK_spec ExpTabCert.y2a).1, (eBoxOK_spec ExpTabCert.y3).1,
    (eBoxOK_spec ExpTabCert.y4).1, (eBoxOK_spec ExpTabCert.y5a).1, (eBoxOK_spec ExpTabCert.y6).1, (eBoxOK_spec ExpTabCert.y7).1]

/-- **`P` for `Y_n`.** -/
theorem pY_ok (fma : Bool) {u g : Binary64} {n x : ℝ} (hn : 16 ≤ n) (hx : 0 < x) (hx1 : x < n) (fu : Fin64 u) (fg : Fin64 g)
    (hu : Rl (val u) (1 / rE n x) 4) (hg : Rl (val g) (gE n x) 16) (hr : 9 ≤ rE n x) (hs : s3 * gE n x ≤ 99 / 100) :
    Fin64 (eP fma true u g) ∧ |val (eP fma true u g) - 1| ≤ 3 / 10 ∧ ∃ k : ℕ, k < 3 ∧ (k : ℝ) ≤ 3 * s3 * gE n x ∧ 3 * s3 * gE n x ≤ k + 1 ∧
      |val (eP fma true u g) - wC 3 k (pY k) (eY k) n x| ≤ (5720 + 7511 * rE n x) / 2 ^ 40 := by
  obtain ⟨fa, ea, a0⟩ := arg_ok fma (by norm_num) le_rfl cY8.1 cY8.2 fg hg (gE_pos hx hx1) hs
  have r0 := rE_pos hx hx1
  have z0 : 0 ≤ s3 * gE n x := mul_nonneg (by rw [s3]; norm_num) (gE_pos hx hx1).le
  have U0 : 0 < 1 / rE n x := by positivity
  have U1 : 1 / rE n x ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hr
  obtain ⟨eu, u8⟩ := u_ok hu U0 U1
  have u1 := u8.trans (by norm_num : (1 : ℝ) / 8 ≤ 1)
  have a1 := abs_le.1 ea
  set a := maM .nearest fma g (f64w 0x403f4fcd08387df6) (f64w 0xbfe0000000000000) with ha
  obtain ⟨i, i8, mi, wi, ft, vt⟩ := rint8 fa a0 (by norm_num at a1; linarith only [a1.2, hs])
  set t := a - (mgF a - f64w wMagic) with hT
  have eP' : eP fma true u g = e2F fma 3 ((wY i).map fls) u t := by simp only [eP, ite_true, ← rY_eq i8 wi, ha, hT]
  obtain ⟨w1, w2, w3, w4⟩ := wY_ok i i8
  have ta : |val t| ≤ 1 := by rw [vt]; exact mi.trans (by norm_num)
  obtain ⟨f, e⟩ := e2_ok fma le_rfl w2 (y_wsOK i i8) w3 fu u1 ft ta
  have et : |val t - (8 * (s3 * gE n x) - 1 / 2 - i)| ≤ 1 / 2 ^ 45 := by
    rw [vt, show val a - i - (8 * (s3 * gE n x) - 1 / 2 - i) = val a - (8 * (s3 * gE n x) - 1 / 2) by ring]; exact ea
  have mi := abs_le.1 mi
  have t0 : -(1 / 2) - 1 / 128 ≤ 8 * (s3 * gE n x) - 1 / 2 - (i : ℕ) := by norm_num at a1 ⊢; linarith only [a1.2, mi.1]
  have t1 : 8 * (s3 * gE n x) - 1 / 2 - (i : ℕ) ≤ 1 / 2 + 1 / 128 := by norm_num at a1 ⊢; linarith only [a1.1, mi.2]
  obtain ⟨k, k3, k0, k1, go⟩ := y_cells hn hx hx1 hs i i8 t0 t1
  rw [eP']
  refine ⟨f, near1 e (ne_ok w4 u8 ta), k, k3, k0, k1, ?_⟩
  refine (fin_ok w1 e u1 ta U0 (by linarith only [U1]) (abs_le.2 ⟨by linarith only [t0], by linarith only [t1]⟩) eu et go).trans ?_
  rw [div_div_eq_mul_div, div_one]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith only [r0]

end Mathri.Special.BesselN.F32
