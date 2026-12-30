/-
The start of the low side (`lowX`): from the parameters, `x`, `1 - x` and `D` to the exponent. Either the program gives 0 and the exponent is above
1250 (`low_out`), or what it computed meets `LowIn` and the exponent is right (`low_in`).
-/
module

public import Mathri.Special.BetaincReg.F64.LowIn
public import Mathri.Special.BetaincReg.F64.LowX
public import Mathri.Special.F64.WpMore
import Mathri.Special.F64.RootScale
import Mathri.Special.BetaincReg.F64.Dif
import Mathri.Special.BetaincReg.F64.ScaleP
import Mathri.Special.BetaincReg.F64.DWMul
import Mathri.Special.BetaincReg.F64.LowD
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.RootFaithful

set_option exponentiation.threshold 2000

/-- `x·f1`, at least `2^-880`. -/
def lowXs (x : Pair) (f1 : Binary64) : Pair :=
  let z := pSc x f1
  if z.1 < d64 0x08f0000000000000 then (d64 0x08f0000000000000, d64 0) else z

/-- What `low` starts from: `s = 2^(-2m)`; `d` is `D`, or a bound that `D` is below. -/
structure LowPre (a c e f1 : Binary64) (x y d : Pair) (s X D : ℝ) (m : ℕ) : Prop where
  fa : Fin64 a
  fc : Fin64 c
  a0 : 8 ≤ val a
  c0 : 8 ≤ val c
  hs : s = 1 / 2 ^ (2 * m)
  hm : m = 0 ∧ val a ≤ 2 ^ 600 ∧ val c ≤ 2 ^ 600 ∨ m = 200 ∧ 2 ^ 600 ≤ val a + val c
  fe : Fin64 e
  ve : val e = s
  ff : Fin64 f1
  vf : val f1 = 2 ^ m
  xl : 1 / 2 ^ 1074 ≤ X
  x1 : X < 1
  hx : Dw 0 x X
  nx : Nm x
  hy : Dw 0 y (1 - X)
  ny : Nm y
  hD : D = (val a + val c) * X - val a
  neg : val d.1 ≤ 0
  l1 : -val d.1 ≤ 2 ^ 460 * 2 ^ m
  l2 : -val d.1 ≤ (1 + 1 / 2 ^ 30) * -D + 1 / 2 ^ 30
  hd : (∃ D0, Dw 0 d D0 ∧ Nm d ∧ |D0 - D| ≤ 1 / 2 ^ 100 * |D| + 1 / 2 ^ 108) ∨ 2 ^ 100 * val a ≤ (-val d.1) ^ 2
  fd : Fin64 d.1

variable {a c e f1 : Binary64} {x y d : Pair} {s X D : ℝ} {m : ℕ}

theorem LowPre.sz (h : LowPre a c e f1 x y d s X D m) :
    1 / 2 ^ 400 ≤ s ∧ s ≤ 1 ∧ val a * s ≤ 2 ^ 624 ∧ val c * s ≤ 2 ^ 624 ∧ 16 ≤ (val a + val c) * s ∧ (val a + val c) * s ≤ 2 ^ 625 ∧ m ≤ 200 := by
  have a1 := val_le_1024 h.fa
  have c1 := val_le_1024 h.fc
  have a0 := h.a0
  have c0 := h.c0
  rw [h.hs]
  rcases h.hm with ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩
  · norm_num at h1 h2 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h1, h2, a0, c0]
  · norm_num at h1 a1 c1 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h1, a1, c1]

/-- `a·s`, exact. -/
theorem LowPre.as (h : LowPre a c e f1 x y d s X D m) :
    (Fin64 (a * e) ∧ val (a * e) = val a * s) ∧ (Fin64 (c * e) ∧ val (c * e) = val c * s) ∧
      (Fin64 (a * e * f1) ∧ val (a * e * f1) = val a * s * 2 ^ m) := by
  obtain ⟨s0, s1, a1, c1, -, -, m2⟩ := h.sz
  have key : ∀ {z : Binary64}, Fin64 z → 8 ≤ val z → val z * s ≤ 2 ^ 624 → Fin64 (z * e) ∧ val (z * e) = val z * s := fun {z} fz z0 z1 => by
    have vz : val z = val z * 2 ^ (2 * m) / 2 ^ (2 * m) := by field_simp
    have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
    have b : |val z * val e| ≤ 2 ^ 1000 := by
      rw [h.ve, abs_of_pos (mul_pos (by linarith only [z0]) sp)]; exact z1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    obtain ⟨f, v, -⟩ := op_mul fz h.fe b
    refine ⟨f, ?_⟩
    rw [v, h.ve]
    refine Mathri.F64.roundAt_of_onGrid ?_
    have e1 : val z * s = val z * 2 ^ (-((2 * m : ℕ) : ℤ)) := by rw [h.hs, zpow_neg, zpow_natCast, one_div]
    rw [e1]
    refine onGrid_scale_down (k := ((2 * m : ℕ) : ℤ) - 1022) (onGrid_val fz) ?_ (by omega)
    rw [abs_of_pos (by linarith only [z0])]
    refine le_trans ?_ z0
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  obtain ⟨f1', v1⟩ := key h.fa h.a0 a1
  refine ⟨⟨f1', v1⟩, key h.fc h.c0 c1, ?_⟩
  have p : 0 < val a * s := mul_pos (by linarith only [h.a0]) (lt_of_lt_of_le (by positivity) s0)
  have b2 : val a * s * 2 ^ m ≤ 2 ^ 1000 := by
    have := mul_le_mul a1 (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) m2) (by positivity) (by positivity)
    exact this.trans (by norm_num)
  obtain ⟨f2, v2⟩ := scale_exact f1' h.ff (m := (m : ℤ)) (by rw [h.vf, zpow_natCast]) (onGrid_scale_up (onGrid_val f1') (by positivity)) (by
    rw [v1, zpow_natCast, abs_of_pos (by positivity)]; exact_mod_cast b2)
  exact ⟨f2, by rw [v2, v1, zpow_natCast]⟩

/-- The scaled `x` stands for `T`, not below it. -/
theorem LowPre.xs (h : LowPre a c e f1 x y d s X D m) : ∃ T, Dw 0 (lowXs x f1) T ∧ Nm (lowXs x f1) ∧ 1 / 2 ^ 881 ≤ T ∧ T ≤ 2 ^ 200 ∧
    X * 2 ^ m ≤ (1 + 1 / 2 ^ 40) * T ∧ (T = X * 2 ^ m ∨ m = 0 ∧ T = 1 / 2 ^ 880) := by
  have m2 := h.sz.2.2.2.2.2.2
  have P1 : (2 : ℝ) ^ m ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) m2
  have P0 : (0 : ℝ) < 2 ^ m := by positivity
  have x0 : 0 < X := lt_of_lt_of_le (by positivity) h.xl
  have hh := (Dw.head h.hx (by norm_num)).2.2
  have xh : |val x.1| ≤ 2 := by
    have := abs_add_le (val x.1 - X) X
    rw [sub_add_cancel] at this
    rw [abs_of_pos x0] at this hh
    norm_num at hh; linarith only [this, hh, h.x1]
  obtain ⟨u1, u2⟩ := Da.up h.hx h.ff h.vf ((mul_le_mul xh P1 P0.le (by norm_num)).trans (by norm_num))
  have T0 : 0 < X * 2 ^ m := mul_pos x0 P0
  have hz : Dw 0 (pSc x f1) (X * 2 ^ m) := Da.mono u1 (by simp)
  have T1 : X * 2 ^ m ≤ 2 ^ 200 := (mul_le_mul h.x1.le P1 P0.le (by norm_num)).trans (by rw [one_mul])
  have zh := (Dw.head hz (by norm_num)).2.2
  rw [abs_of_pos T0] at zh
  have zh' := abs_le.1 zh
  obtain ⟨f8, v8⟩ := of_decodes (w := 0x08f0000000000000) (q := 1 / 2 ^ 880) (by decide +kernel)
  have v8 : val (d64 0x08f0000000000000) = 1 / 2 ^ 880 := by have q : val (d64 0x08f0000000000000) = _ := v8; rw [q]; push_cast; rfl
  have e881 : (1 : ℝ) / 2 ^ 881 = 1 / 2 * (1 / 2 ^ 880) := by norm_num
  have q0 : (0 : ℝ) < 1 / 2 ^ 880 := by positivity
  rw [lowXs]
  split_ifs with t <;> rw [lt_iff hz.fh f8, v8] at t
  · obtain ⟨g1, g2⟩ := Dw.single f8 d64_zero.1 d64_zero.2
    rw [v8] at g1
    refine ⟨1 / 2 ^ 880, g1, g2, by rw [e881]; linarith only [q0], by norm_num, ?_, .inr ⟨?_, rfl⟩⟩
    · generalize (1 : ℝ) / 2 ^ 880 = q at *; norm_num at zh' ⊢; linarith only [zh'.1, t, q0]
    · rcases h.hm with g | g
      · exact g.1
      · exfalso
        rw [g.1] at zh'
        have k := mul_le_mul_of_nonneg_right h.xl (by positivity : (0 : ℝ) ≤ 2 ^ 200)
        have k2 : (4 : ℝ) * (1 / 2 ^ 880) ≤ 1 / 2 ^ 1074 * 2 ^ 200 := by norm_num
        have k3 := k2.trans k
        generalize (1 : ℝ) / 2 ^ 880 = q at *
        generalize X * 2 ^ 200 = z at *
        norm_num at zh'; linarith only [zh'.1, t, k3, q0]
  · refine ⟨X * 2 ^ m, hz, u2 h.nx, ?_, T1, by norm_num; linarith only [T0], .inl rfl⟩
    rw [e881]; rw [not_lt] at t
    generalize (1 : ℝ) / 2 ^ 880 = q at *; norm_num at zh' ⊢; linarith only [zh'.2, t, T0]

/-- `a·s + c·s`. -/
theorem LowPre.rs (h : LowPre a c e f1 x y d s X D m) : Dw 0 (t2s (a * e) (c * e)) ((val a + val c) * s) ∧ Nm (t2s (a * e) (c * e)) := by
  obtain ⟨s0, s1, a1, c1, r0, r1, m2⟩ := h.sz
  obtain ⟨⟨fa, va⟩, ⟨fc, vc⟩, -⟩ := h.as
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have b : (2 : ℝ) ^ 624 ≤ 2 ^ 899 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have pa : 0 < val a * s := mul_pos (by linarith only [h.a0]) sp
  have pc : 0 < val c * s := mul_pos (by linarith only [h.c0]) sp
  obtain ⟨g1, g2, ts⟩ := t2s_x fa fc (by rw [va, abs_of_pos pa]; exact a1.trans b) (by rw [vc, abs_of_pos pc]; exact c1.trans b)
  have q := ts.sum
  exact ⟨⟨g1, g2, ts.err.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by norm_num)), by
    rw [q, va, vc, ← add_mul, sub_self, abs_zero]; positivity⟩, ts.err⟩

/-- The second test. -/
theorem lx2_ok {rx af : Binary64} {P G : ℝ} (fr : Fin64 rx) (fa : Fin64 af) (vf : val af = G) (G0 : 1 / 2 ^ 397 ≤ G) (G1 : G ≤ 2 ^ 824)
    (hr : |val rx - P| ≤ 1 / 2 ^ 40 * P) : (lx2 rx af = true → P ≤ 1 / 2 ^ 269 * G) ∧ (lx2 rx af = false → 1 / 2 ^ 271 * G ≤ P) := by
  obtain ⟨fT, vT⟩ := of_decodes (w := 0x2f10000000000000) (q := 1 / 2 ^ 270) (by decide +kernel)
  have vT : val (d64 0x2f10000000000000) = 1 / 2 ^ 270 := by have q : val (d64 0x2f10000000000000) = _ := vT; rw [q]; push_cast; rfl
  have Gp : 0 < G := lt_of_lt_of_le (by positivity) G0
  have e : |val af * val (d64 0x2f10000000000000)| = 1 / 2 ^ 270 * G := by rw [vf, vT, mul_comm, abs_of_pos (by positivity)]
  obtain ⟨f, -, er⟩ := op_mul fa fT (by rw [e]; exact (mul_le_mul_of_nonneg_left G1 (by positivity)).trans (by norm_num))
  rw [e, vf, vT, mul_comm G] at er
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 40 * (1 / 2 ^ 270 * G) :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left G0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 270)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 40))
  have er' := abs_le.1 er
  have hr' := abs_le.1 hr
  rw [show (1 : ℝ) / 2 ^ 269 = 2 * (1 / 2 ^ 270) by norm_num, show (1 : ℝ) / 2 ^ 271 = 1 / 2 * (1 / 2 ^ 270) by norm_num, mul_assoc, mul_assoc]
  have Q0 : 0 < 1 / 2 ^ 270 * G := by positivity
  rw [lx2, decide_eq_true_eq, decide_eq_false_iff_not, lt_iff fr f, not_lt]
  generalize 1 / 2 ^ 270 * G = Q at *
  generalize (1 : ℝ) / 2 ^ 1000 = z at *
  constructor <;> intro k <;> norm_num at er' hr' t ⊢ <;> linarith only [er'.1, er'.2, hr'.1, hr'.2, t, k, Q0]

/-- `(a + c)·x`, scaled. -/
theorem LowPre.rxp (b : Bool) (h : LowPre a c e f1 x y d s X D m) {T : ℝ} (hT : Dw 0 (lowXs x f1) T) (T0 : 1 / 2 ^ 881 ≤ T) (T1 : T ≤ 2 ^ 200) :
    Dw 3 (pMul b (t2s (a * e) (c * e)) (lowXs x f1)) ((val a + val c) * s * T) := by
  obtain ⟨-, -, -, -, r0, r1, -⟩ := h.sz
  have rg : ∀ {z : ℝ}, 1 / 2 ^ 890 ≤ z → z ≤ 2 ^ 890 → Rg z := fun {z} h1 h2 => by
    have : 0 < z := lt_of_lt_of_le (by positivity) h1
    exact ⟨by rwa [abs_of_pos this], by rwa [abs_of_pos this]⟩
  have Tp : 0 < T := lt_of_lt_of_le (by positivity) T0
  have := (Dw.mul b h.rs.1 hT (by norm_num) (by norm_num) (rg (le_trans (by norm_num) r0) (r1.trans (by norm_num)))
    (rg (le_trans (by norm_num) T0) (T1.trans (by norm_num)))
    (rg (le_trans (by norm_num) (mul_le_mul r0 T0 (by positivity) (by linarith only [r0]))) ((mul_le_mul r1 T1 Tp.le (by positivity)).trans (by norm_num)))).1
  exact this.mono (by norm_num)

/-- The tests. -/
theorem LowPre.tests (b : Bool) (h : LowPre a c e f1 x y d s X D m) :
    ((lx1 (a * e) (c * e) d.1 (pSc d e).1 || lx2 (pMul b (t2s (a * e) (c * e)) (lowXs x f1)).1 (a * e * f1)) = true → 1250 < lPhi (val a) (val c) D) ∧
    ((lx1 (a * e) (c * e) d.1 (pSc d e).1 || lx2 (pMul b (t2s (a * e) (c * e)) (lowXs x f1)).1 (a * e * f1)) = false →
      ¬2 ^ 100 * val a ≤ (-val d.1) ^ 2 ∧ (-val d.1) ^ 2 ≤ 2601 * min (val a) (val c + -val d.1) + 1 ∧ 1 / 2 ^ 271 ≤ 1 + D / val a ∧
        Dw 0 (lowXs x f1) (X * 2 ^ m) ∧ Nm (lowXs x f1) ∧ 1 / 2 ^ 881 ≤ X * 2 ^ m) := by
  obtain ⟨s0, s1, a1, c1, r0, r1, m2⟩ := h.sz
  obtain ⟨⟨fa, va⟩, ⟨fc, vc⟩, ⟨ff, vf⟩⟩ := h.as
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have ap : 0 < val a := by linarith only [h.a0]
  have cp : 0 < val c := by linarith only [h.c0]
  have x0 : 0 < X := lt_of_lt_of_le (by positivity) h.xl
  have P0 : (0 : ℝ) < 2 ^ m := by positivity
  have P1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have P2 : (2 : ℝ) ^ m ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) m2
  have sm : s * (2 ^ m * 2 ^ m) = 1 := by rw [h.hs, two_mul, pow_add]; field_simp
  have L0 : 0 ≤ -val d.1 := by linarith only [h.neg]
  have l1 := h.l1
  have hD1 : -val a < D := by rw [h.hD]; have := mul_pos (add_pos ap cp) x0; linarith only [this]
  have hD2 : D < val c := by rw [h.hD]; have := mul_pos (add_pos ap cp) (sub_pos.2 h.x1); linarith only [this]
  -- the first test
  have ls : -val d.1 * (-val d.1 * s) ≤ 2 ^ 920 := by
    have k := mul_le_mul_of_nonneg_right (mul_le_mul l1 l1 L0 (by positivity)) sp.le
    refine le_trans (le_of_eq (by ring)) (k.trans (le_of_eq ?_))
    rw [show 2 ^ 460 * 2 ^ m * (2 ^ 460 * 2 ^ m) * s = 2 ^ 460 * 2 ^ 460 * (s * (2 ^ m * 2 ^ m)) by ring, sm]; norm_num
  have l2 : -val d.1 * s ≤ 2 ^ 460 := by
    refine (mul_le_mul_of_nonneg_right l1 sp.le).trans ?_
    have : (2 : ℝ) ^ m * s ≤ 1 := by rw [← sm, mul_comm]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left P0.le P1) sp.le
    rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) this
  have e460 : (2 : ℝ) ^ 460 ≤ 2 ^ 624 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have ds : |val (pSc d e).1 - val d.1 * s| ≤ 1 / 2 ^ 53 * (-val d.1 * s) + 1 / 2 ^ 1075 ∧ Fin64 (pSc d e).1 := by
    have b : |val d.1 * val e| = -val d.1 * s := by rw [h.ve, abs_mul, abs_of_nonpos h.neg, abs_of_pos sp]
    obtain ⟨f, v, -⟩ := op_mul h.fd h.fe (by rw [b]; exact l2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have er := u_eta (val d.1 * val e)
    rw [← v, b, h.ve] at er
    exact ⟨er, f⟩
  have ls0 : 0 ≤ -val d.1 * s := mul_nonneg L0 sp.le
  obtain ⟨t1, t2⟩ := lx1_ok fa fc h.fd ds.2 va vc s0 h.a0 h.c0 a1 c1 h.neg (by
    rw [show -val (pSc d e).1 - -val d.1 * s = -(val (pSc d e).1 - val d.1 * s) by ring, abs_neg]
    refine ds.1.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) ls0) (by norm_num))) (ls.trans (by norm_num)) (l2.trans e460)
  -- the second
  obtain ⟨T, hT, nT, T0, T1, T2, T3⟩ := h.xs
  have hr := (Dw.head (h.rxp b hT T0 T1) (by norm_num)).2.2
  have Tp : 0 < T := lt_of_lt_of_le (by positivity) T0
  have Pp : 0 < (val a + val c) * s * T := by positivity
  have as0 : 8 / 2 ^ 400 ≤ val a * s := (by norm_num : (8 : ℝ) / 2 ^ 400 ≤ 8 * (1 / 2 ^ 400)).trans (mul_le_mul h.a0 s0 (by positivity) ap.le)
  have as1 : 0 < val a * s := mul_pos ap sp
  have q1 := lx2_ok (h.rxp b hT T0 T1).fh ff vf (le_trans (by norm_num) (as0.trans (le_mul_of_one_le_right as1.le P1)))
    ((mul_le_mul a1 P2 P0.le (by positivity)).trans (by norm_num)) (by
      refine hr.trans ?_
      rw [abs_of_pos Pp]; exact mul_le_mul_of_nonneg_right (by norm_num) Pp.le)
  obtain ⟨t3, t4⟩ := q1
  have U : 1 + D / val a = (val a + val c) * X / val a := by rw [h.hD]; field_simp; ring
  constructor
  · intro k
    rcases Bool.or_eq_true_iff.1 k with k | k
    · exact far1 h.a0 h.c0 hD1 L0 h.l2 (t1 k)
    · refine far2 h.a0 h.c0 hD1 hD2 ?_
      have k := t3 k
      rw [U, div_le_iff₀ ap]
      have z : (val a + val c) * X * (s * 2 ^ m) ≤ (1 + 1 / 2 ^ 40) * (1 / 2 ^ 269 * val a) * (s * 2 ^ m) := by
        have g := mul_le_mul_of_nonneg_left T2 (by positivity : 0 ≤ (val a + val c) * s)
        have g2 := mul_le_mul_of_nonneg_left k (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 40)
        linarith only [g, g2]
      have z := le_of_mul_le_mul_right z (by positivity)
      refine z.trans ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) ap.le
  · intro k
    obtain ⟨k1, k2⟩ := Bool.or_eq_false_iff.1 k
    have k1 := t2 k1
    have k2 := t4 k2
    have T4 : T = X * 2 ^ m := by
      rcases T3 with g | ⟨rfl, g⟩
      · exact g
      · exfalso
        have hm : val a ≤ 2 ^ 600 ∧ val c ≤ 2 ^ 600 := by
          rcases h.hm with g | g
          · exact g.2
          · exact absurd g.1 (by norm_num)
        have s1' : s = 1 := by rw [h.hs]; norm_num
        rw [g, s1', pow_zero, mul_one, mul_one, mul_one] at k2
        have a := mul_le_mul_of_nonneg_left h.a0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 271)
        have b := mul_le_mul_of_nonneg_right (add_le_add hm.1 hm.2) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 880)
        have := (a.trans k2).trans b
        norm_num at this
    rw [T4] at hT T0 k2
    refine ⟨fun g => ?_, k1, ?_, hT, nT, T0⟩
    · -- the bound is far beyond
      have := min_le_left (val a) (val c + -val d.1)
      norm_num at g; linarith only [g, k1, this, h.a0]
    · rw [U, le_div_iff₀ ap]
      refine le_of_mul_le_mul_right (a := s * 2 ^ m) ?_ (by positivity)
      linarith only [k2]

end Mathri.Special.BetaincReg.F64
