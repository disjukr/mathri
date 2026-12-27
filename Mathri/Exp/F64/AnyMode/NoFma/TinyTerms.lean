/-
The terms of the sum of `Mathri.Exp.NoFmaAlt.tinyDir` in any mode (`terms`).
-/
module

public import Mathri.Exp.F64.AnyMode.NoFma.Tiny
import Mathri.Exp.F64.IN.TinyErr
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F64.Ends
import Mathri.F64.EndsX
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.TwoSum
import Mathri.Exp2.F64.IN.Fast

@[expose] public section

namespace Mathri.Exp.NoFmaAlt

open Mathri.IR Mathri.F64 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The terms -/

section
variable {m : Mode} {x : Binary64}

/-- `a·b` is exact: the halves have `26` and `27` bits. -/
private theorem ab_onGrid {t a b : ℝ} {M : ℕ} {E : ℤ} (vt : val (tdT x) = t)
    (vx : val (tdT x) = (M : ℝ) * 2 ^ E) (m1 : M < 2 ^ 53) (tlo : 1 / 2 ^ 56 ≤ t)
    (vh : a = ((M / 2 ^ 27 : ℕ) : ℝ) * 2 ^ (E + 27)) (hbd : b = t - a) : OnGrid (a * b) := by
  have pE := two_zpow_pos E
  set K := M / 2 ^ 27 with hK
  set L := M % 2 ^ 27 with hL
  have hM : M = 2 ^ 27 * K + L := (Nat.div_add_mod M (2 ^ 27)).symm
  have vb2 : b = (L : ℝ) * 2 ^ E := by
    rw [hbd, ← vt, vx, vh, hM, zpow_add₀ (by norm_num)]
    push_cast
    rw [show (2 : ℝ) ^ (27 : ℤ) = 2 ^ 27 by norm_num]
    ring
  have hK1 : K < 2 ^ 26 := by omega
  have hL1 : L < 2 ^ 27 := Nat.mod_lt _ (by norm_num)
  have hKL : K * L < 2 ^ 53 := by
    have := Nat.mul_lt_mul'' hK1 hL1
    omega
  have e : a * b = (((K * L : ℕ) : ℤ) : ℝ) * 2 ^ (2 * E + 27) := by
    rw [vh, vb2, show 2 * E + 27 = (E + 27) + E by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)
      (E + 27) E]
    push_cast; ring
  rw [e]
  have Elo : -200 ≤ E := by
    by_contra c
    have h2' : (M : ℝ) < 2 ^ 53 := by exact_mod_cast m1
    have h3 : t < 2 ^ 53 * 2 ^ E := by rw [← vt, vx]; exact mul_lt_mul_of_pos_right h2' pE
    have h4 : (2 : ℝ) ^ 53 * 2 ^ E ≤ 1 / 2 ^ 56 := by
      rw [show (1 : ℝ) / 2 ^ 56 = 2 ^ 53 * 2 ^ (-109 : ℤ) by norm_num]
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega))
        (by norm_num)
    linarith only [h3, h4, tlo]
  refine onGrid_of_int _ _ ?_ (by omega)
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hKL

/-- `x·(C3 + x·C4)` in any mode. -/
private theorem cube_near (hx : Fin64 x) {t : ℝ} (htd : t = |val x|) (tlo : 1 / 2 ^ 56 ≤ t)
    (thi : t ≤ 1 / 2 ^ 38) :
    Fin64 (ExecFloat.Binary.mul x (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits
    Mathri.Exp.wC3t) (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits Mathri.Exp.wC4t) m) m) m) ∧
      |val (ExecFloat.Binary.mul x (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits
    Mathri.Exp.wC3t) (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits Mathri.Exp.wC4t) m) m) m) - val x * (1 / 6 + val x / 24)| ≤ t / 2 ^ 51 ∧
      |val (ExecFloat.Binary.mul x (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits
    Mathri.Exp.wC3t) (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits Mathri.Exp.wC4t) m) m) m)| ≤ t / 3 := by
  have t0' : 0 < t := lt_of_lt_of_le (by norm_num) tlo
  have t1 : t ≤ 1 := thi.trans (by norm_num)
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast (2 : ℝ) 64]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have le1 : ∀ v : ℝ, |v| ≤ 1 → |v| ≤ 2 ^ (1023 : ℤ) := fun v h =>
    h.trans (le_trans (by norm_num) big)
  have hη : (η : ℝ) ≤ 1 / 2 ^ 1000 := η_le'
  have hu : 2 * (u : ℝ) = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have err : ∀ v : ℝ, |Model.roundAt fmt v m - v| ≤ |v| / 2 ^ 52 + 2 * η := fun v => by
    have := roundAtM_err m v
    rwa [hu, one_div_mul_eq_div] at this
  obtain ⟨f4, v4⟩ : Fin64 (ExecFloat.Binary.ofNatBits Mathri.Exp.wC4t : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits Mathri.Exp.wC4t : Binary64) - 1 / 24| ≤ 1 / 2 ^ 58 := by
    have := of_decodes (w := Mathri.Exp.wC4t) (q := 6004799503160661 / 2 ^ 57) (by decide +kernel)
    refine ⟨this.1, le_of_eq_of_le (congrArg (fun z => |z - 1 / 24|) this.2) ?_⟩
    rw [abs_le]; constructor <;> norm_num
  obtain ⟨f3, v3⟩ : Fin64 (ExecFloat.Binary.ofNatBits Mathri.Exp.wC3t : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits Mathri.Exp.wC3t : Binary64) - 1 / 6| ≤ 1 / 2 ^ 56 := by
    have := of_decodes (w := Mathri.Exp.wC3t) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
    refine ⟨this.1, le_of_eq_of_le (congrArg (fun z => |z - 1 / 6|) this.2) ?_⟩
    rw [abs_le]; constructor <;> norm_num
  set c4 := val (ExecFloat.Binary.ofNatBits Mathri.Exp.wC4t : Binary64) with hc4
  set c3 := val (ExecFloat.Binary.ofNatBits Mathri.Exp.wC3t : Binary64) with hc3
  set y := val x with hyd
  have c4a : |c4| ≤ 1 / 16 := by
    have := abs_le.1 v4; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have c3a : |c3| ≤ 3 / 16 := by
    have := abs_le.1 v3; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have yt : |y| = t := htd.symm
  have p4 : |y * c4| ≤ t / 16 := by
    rw [abs_mul, yt]
    exact (mul_le_mul_of_nonneg_left c4a t0'.le).trans_eq (by ring)
  obtain ⟨fxc, vxc⟩ := mulM_spec m hx f4 (le1 _ (by
    rw [← hyd, ← hc4]; linarith only [p4, t1]))
  rw [← hyd, ← hc4] at vxc
  set xc := val (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits Mathri.Exp.wC4t) m) with hxc
  have exc := err (y * c4)
  rw [← vxc] at exc
  have xca : |xc| ≤ t / 8 := by
    have := abs_le_of_sub exc
    linarith only [this, p4, hη, tlo]
  obtain ⟨f34, v34⟩ := addM_spec m f3 fxc (le1 _ (by
    rw [← hc3, ← hxc]
    exact (abs_add_le _ _).trans (by linarith only [c3a, xca, t1])))
  rw [← hc3, ← hxc] at v34
  set c34 := val (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits Mathri.Exp.wC3t)
    (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits Mathri.Exp.wC4t) m) m) with hc34
  have e34' := err (c3 + xc)
  rw [← v34] at e34'
  have s34 : |c3 + xc| ≤ 1 / 5 := (abs_add_le _ _).trans (by linarith only [c3a, xca, thi])
  have e34 : |c34 - (1 / 6 + y / 24)| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 54 := by
    have h4 : |xc - y / 24| ≤ t / 2 ^ 51 := by
      have s := abs_sub_le xc (y * c4) (y / 24)
      have e : |y * c4 - y / 24| ≤ t / 2 ^ 58 := by
        rw [show y * c4 - y / 24 = y * (c4 - 1 / 24) by ring, abs_mul, yt]
        exact (mul_le_mul_of_nonneg_left v4 t0'.le).trans_eq (by ring)
      linarith only [s, e, exc, p4, hη, tlo]
    rw [show c34 - (1 / 6 + y / 24) = (c34 - (c3 + xc)) + (c3 - 1 / 6) + (xc - y / 24) by ring]
    have := (abs_add_le _ _).trans (add_le_add (abs_add_le (c34 - (c3 + xc)) (c3 - 1 / 6))
      (le_refl |xc - y / 24|))
    linarith only [this, e34', s34, v3, h4, hη, thi]
  have c34a : |c34| ≤ 1 / 4 := by
    have := abs_le_of_sub e34'
    linarith only [this, s34, hη]
  have p34 : |y * c34| ≤ t / 4 := by
    rw [abs_mul, yt]
    exact (mul_le_mul_of_nonneg_left c34a t0'.le).trans_eq (by ring)
  obtain ⟨fw, vw⟩ := mulM_spec m hx f34 (le1 _ (by
    rw [← hyd, ← hc34]; linarith only [p34, t1]))
  rw [← hyd, ← hc34] at vw
  set w := val (ExecFloat.Binary.mul x (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits
    Mathri.Exp.wC3t) (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits Mathri.Exp.wC4t) m) m) m)
    with hwd
  have ew' := err (y * c34)
  rw [← vw] at ew'
  have ew : |w - y * (1 / 6 + y / 24)| ≤ t / 2 ^ 51 := by
    have s := abs_sub_le w (y * c34) (y * (1 / 6 + y / 24))
    have e : |y * c34 - y * (1 / 6 + y / 24)| ≤ t * (1 / 2 ^ 53 + 1 / 2 ^ 54) := by
      rw [← mul_sub, abs_mul, yt]
      exact mul_le_mul_of_nonneg_left e34 t0'.le
    linarith only [s, e, ew', p34, hη, tlo]
  have wa : |w| ≤ t / 3 := by
    have := abs_le_of_sub ew'
    linarith only [this, p34, hη, tlo]
  exact ⟨fw, ew, wa⟩

/-- The bound of the rest, from the facts of the split `t = a + b`. -/
private theorem rest_near (hx : Fin64 x) {t a b : ℝ} (htd : t = |val x|) (ft : Fin64 (tdT x))
    (vt : val (tdT x) = t) (fb : Fin64 (tdB m x)) (vb : val (tdB m x) = b) (hbd : b = t - a)
    (b0 : 0 ≤ b) (b1 : b ≤ t / 2 ^ 25) (tlo : 1 / 2 ^ 56 ≤ t) (thi : t ≤ 1 / 2 ^ 38)
    (vhh : val (tdH m x) = a * a / 2) (vab : val (tdAB m x) = a * b) :
    Fin64 (tdRest m x) ∧
      |val (tdRest m x) - (Real.exp (val x) - 1 - val x - val (tdH m x) - val (tdAB m x))|
        ≤ t ^ 2 / 2 ^ 86 ∧
      |Real.exp (val x) - 1 - val x - val (tdH m x) - val (tdAB m x)| ≤ t ^ 2 / 2 ^ 37 := by
  have t0' : 0 < t := lt_of_lt_of_le (by norm_num) tlo
  have t1 : t ≤ 1 := thi.trans (by norm_num)
  have x2 : val x ^ 2 = t ^ 2 := by rw [htd, sq_abs]
  have X0 : 1 / 2 ^ 112 ≤ t ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) tlo 2
    rwa [div_pow, one_pow, ← pow_mul] at this
  have X1 : t ^ 2 ≤ 1 / 2 ^ 76 := by
    have := pow_le_pow_left₀ t0'.le thi 2
    rwa [div_pow, one_pow, ← pow_mul] at this
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast (2 : ℝ) 64]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have le1 : ∀ v : ℝ, |v| ≤ 1 → |v| ≤ 2 ^ (1023 : ℤ) := fun v h =>
    h.trans (le_trans (by norm_num) big)
  obtain ⟨fH, vH⟩ : Fin64 (ExecFloat.Binary.ofNatBits wHalfT : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wHalfT : Binary64) = 1 / 2 := by
    have := of_decodes (w := wHalfT) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  have hη : (η : ℝ) ≤ 1 / 2 ^ 1000 := η_le'
  have hu : 2 * (u : ℝ) = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have err : ∀ v : ℝ, |Model.roundAt fmt v m - v| ≤ |v| / 2 ^ 52 + 2 * η := fun v => by
    have := roundAtM_err m v
    rwa [hu, one_div_mul_eq_div] at this
  have bnd : ∀ v w : ℝ, v = Model.roundAt fmt w m → |w| ≤ 1 / 2 → |v| ≤ 1 := fun v w e h => by
    have := abs_le_of_sub (le_of_eq_of_le (congrArg (fun z => |z - w|) e) (err w))
    linarith only [this, h, hη]
  have bb2 : b * b ≤ t ^ 2 / 2 ^ 50 := by
    have := mul_le_mul b1 b1 b0 (by positivity)
    refine this.trans (le_of_eq ?_); ring
  have bb0 : 0 ≤ b * b := mul_nonneg b0 b0
  obtain ⟨fbb, vbb⟩ := mulM_spec m fb fb (le1 _ (by
    rw [vb, abs_of_nonneg bb0]; linarith only [bb2, X1]))
  rw [vb] at vbb
  set bb := val (ExecFloat.Binary.mul (tdB m x) (tdB m x) m) with hbb
  have ebb := err (b * b)
  rw [← vbb, abs_of_nonneg bb0] at ebb
  have bbn : |bb| ≤ t ^ 2 / 2 ^ 49 := by
    have := abs_le_of_sub ebb
    rw [abs_of_nonneg bb0] at this
    linarith only [this, bb2, hη, X0]
  obtain ⟨fbh, vbh⟩ := mulM_spec m fbb fH (le1 _ (by
    rw [vH, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    rw [← hbb]; linarith only [bbn, X1]))
  rw [← hbb, vH] at vbh
  set bh := val (ExecFloat.Binary.mul (ExecFloat.Binary.mul (tdB m x) (tdB m x) m)
    (ExecFloat.Binary.ofNatBits wHalfT) m) with hbh
  have ebh : |bh - b * b / 2| ≤ t ^ 2 / 2 ^ 100 := by
    have := err (bb * (1 / 2))
    rw [← vbh, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at this
    have s := abs_sub_le bh (bb * (1 / 2)) (b * b / 2)
    have e : |bb * (1 / 2) - b * b / 2| = |bb - b * b| / 2 := by
      rw [show bb * (1 / 2) - b * b / 2 = (bb - b * b) / 2 by ring, abs_div, abs_two]
    linarith only [this, s, e, ebb, bbn, bb2, hη, X0]
  obtain ⟨fsq, vsq⟩ := mulM_spec m ft ft (le1 _ (by
    rw [vt, abs_of_nonneg (mul_nonneg t0'.le t0'.le), ← sq]; linarith only [X1]))
  rw [vt, ← sq] at vsq
  set sq := val (ExecFloat.Binary.mul (tdT x) (tdT x) m) with hsq
  have esq := err (t ^ 2)
  rw [← vsq, abs_of_nonneg (sq_nonneg t)] at esq
  obtain ⟨fw, ew, wa⟩ := cube_near (m := m) hx htd tlo thi
  set y := val x with hyd
  have yt : |y| = t := htd.symm
  set w := val (ExecFloat.Binary.mul x (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits
    Mathri.Exp.wC3t) (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits Mathri.Exp.wC4t) m) m) m) with hwd
  have sqa : |sq| ≤ 2 * t ^ 2 := by
    have := abs_le_of_sub esq
    rw [abs_of_nonneg (sq_nonneg t)] at this
    linarith only [this, hη, X0]
  have pw : |sq * w| ≤ t ^ 2 / 2 ^ 38 := by
    rw [abs_mul]
    refine (mul_le_mul sqa wa (abs_nonneg _) (by positivity)).trans ?_
    have h : 2 * (t / 3) ≤ 1 / 2 ^ 38 := by linarith only [thi, t0']
    have := mul_le_mul_of_nonneg_left h (sq_nonneg t)
    exact le_of_le_of_eq (le_of_eq_of_le (by ring) this) (by ring)
  obtain ⟨fy, vy⟩ := mulM_spec m fsq fw (le1 _ (by
    rw [← hsq, ← hwd]; linarith only [pw, X1]))
  rw [← hsq, ← hwd] at vy
  set z := val (ExecFloat.Binary.mul (ExecFloat.Binary.mul (tdT x) (tdT x) m)
    (ExecFloat.Binary.mul x (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits Mathri.Exp.wC3t)
      (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits Mathri.Exp.wC4t) m) m) m) m) with hzd
  have ez' := err (sq * w)
  rw [← vy] at ez'
  have q4 : |y * (1 / 6 + y / 24)| ≤ t / 5 := by
    rw [abs_mul, yt]
    have : |1 / 6 + y / 24| ≤ 1 / 5 := by
      have := abs_le.1 (show |y| ≤ 1 / 2 ^ 38 from yt ▸ thi)
      rw [abs_le]; constructor <;> linarith only [this.1, this.2]
    exact (mul_le_mul_of_nonneg_left this t0'.le).trans_eq (by ring)
  have ez : |z - t ^ 2 * (y * (1 / 6 + y / 24))| ≤ t ^ 2 / 2 ^ 87 := by
    have s1 := abs_sub_le z (sq * w) (t ^ 2 * (y * (1 / 6 + y / 24)))
    have e1 : |sq * w - t ^ 2 * (y * (1 / 6 + y / 24))| ≤ t ^ 2 * t / 2 ^ 50 := by
      rw [show sq * w - t ^ 2 * (y * (1 / 6 + y / 24)) = (sq - t ^ 2) * w +
        t ^ 2 * (w - y * (1 / 6 + y / 24)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
      have a := mul_le_mul (show |sq - t ^ 2| ≤ t ^ 2 / 2 ^ 51 by
        linarith only [esq, hη, X0]) wa (abs_nonneg _) (by positivity)
      have b' := mul_le_mul_of_nonneg_left ew (sq_nonneg t)
      have c0 : 0 ≤ t ^ 2 * t := mul_nonneg (sq_nonneg t) t0'.le
      nlinarith only [a, b', c0]
    have tt : t ^ 2 * t ≤ t ^ 2 / 2 ^ 38 := by
      have := mul_le_mul_of_nonneg_left thi (sq_nonneg t)
      exact this.trans_eq (by ring)
    have c0 : 0 ≤ t ^ 2 * t := mul_nonneg (sq_nonneg t) t0'.le
    linarith only [s1, e1, ez', pw, tt, hη, X0]
  have za : |z| ≤ t ^ 2 / 2 ^ 38 := by
    have s := abs_sub_abs_le_abs_sub z (t ^ 2 * (y * (1 / 6 + y / 24)))
    have p : |t ^ 2 * (y * (1 / 6 + y / 24))| ≤ t ^ 2 * (t / 5) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul_of_nonneg_left q4 (sq_nonneg t)
    have tt : t ^ 2 * (t / 5) ≤ t ^ 2 / 2 ^ 40 := by
      have h : t / 5 ≤ 1 / 2 ^ 40 := by linarith only [thi]
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg t)).trans_eq (by ring)
    linarith only [s, p, tt, ez, X0]
  have bha : |bh| ≤ t ^ 2 / 2 ^ 50 := by
    have := abs_le_of_sub ebh
    rw [abs_of_nonneg (show 0 ≤ b * b / 2 by linarith only [bb0])] at this
    linarith only [this, bb2, X0]
  obtain ⟨fr, vr⟩ := addM_spec m fbh fy (le1 _ (by
    rw [← hbh, ← hzd]; exact (abs_add_le _ _).trans (by linarith only [bha, za, X1])))
  rw [← hbh, ← hzd] at vr
  have er := err (bh + z)
  have eR : val (tdRest m x) = Model.roundAt fmt (bh + z) m := vr
  rw [← eR] at er
  have ydiv : t ^ 2 * (y * (1 / 6 + y / 24)) = y ^ 3 / 6 + y ^ 4 / 24 := by rw [← x2]; ring
  have taylor := exp_taylor4 (x := y) (by rw [yt]; exact t1)
  rw [yt] at taylor
  have t5 : t ^ 5 / 100 ≤ t ^ 2 / 2 ^ 100 := by
    have h3 : t ^ 3 ≤ 1 / 2 ^ 100 := by
      have := pow_le_pow_left₀ t0'.le thi 3
      exact this.trans (by norm_num)
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    have c0 : 0 ≤ t ^ 5 := by positivity
    have e : t ^ 5 = t ^ 2 * t ^ 3 := by ring
    linarith only [this, c0, e]
  set Rv := Real.exp y - 1 - y - val (tdH m x) - val (tdAB m x) with hRv
  have sqsum : y ^ 2 / 2 = a * a / 2 + a * b + b * b / 2 := by
    rw [x2, hbd]; ring
  have eRv : |Rv - (b * b / 2 + t ^ 2 * (y * (1 / 6 + y / 24)))| ≤ t ^ 2 / 2 ^ 100 := by
    refine le_trans (le_of_eq ?_) (taylor.trans t5)
    congr 1
    rw [hRv, vhh, vab, ydiv]
    linear_combination sqsum
  have near : |val (tdRest m x) - Rv| ≤ t ^ 2 / 2 ^ 86 := by
    have s1 := abs_sub_le (val (tdRest m x)) (bh + z) Rv
    have s2 : |bh + z - Rv| ≤ |bh - b * b / 2| + |z - t ^ 2 * (y * (1 / 6 + y / 24))| +
        |Rv - (b * b / 2 + t ^ 2 * (y * (1 / 6 + y / 24)))| := by
      rw [show bh + z - Rv = (bh - b * b / 2) + (z - t ^ 2 * (y * (1 / 6 + y / 24))) -
        (Rv - (b * b / 2 + t ^ 2 * (y * (1 / 6 + y / 24)))) by ring]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have s3 : |bh + z| ≤ t ^ 2 / 2 ^ 37 := (abs_add_le _ _).trans (by linarith only [bha, za, X0])
    linarith only [s1, s2, s3, er, ebh, ez, eRv, hη, X0]
  have small : |Rv| ≤ t ^ 2 / 2 ^ 37 := by
    have s := abs_sub_abs_le_abs_sub Rv (b * b / 2 + t ^ 2 * (y * (1 / 6 + y / 24)))
    have p : |b * b / 2 + t ^ 2 * (y * (1 / 6 + y / 24))| ≤ t ^ 2 / 2 ^ 38 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by linarith only [bb0]), abs_mul, abs_of_nonneg (sq_nonneg t)]
      have h : |y * (1 / 6 + y / 24)| ≤ 1 / 2 ^ 40 := by linarith only [q4, thi]
      have := mul_le_mul_of_nonneg_left h (sq_nonneg t)
      linarith only [this, bb2, X0]
    linarith only [s, p, eRv, X0]
  exact ⟨fr, near, small⟩

/-- The facts of the split and the squares. -/
theorem terms (hx : Fin64 x) (h1 : 1 / 2 ^ 56 ≤ |val x|) (h2 : |val x| < 1 / 2 ^ 38) :
    Fin64 (tdT x) ∧ val (tdT x) = |val x| ∧ ExecFloat.Binary.toNatBits (tdT x) < 2 ^ 63 ∧
      Fin64 (tdH m x) ∧ Fin64 (tdAB m x) ∧ Fin64 (tdRest m x) ∧
      0 ≤ val (tdH m x) ∧ val (tdH m x) ≤ |val x| ^ 2 ∧ OnGrid (val (tdH m x)) ∧
      |val x| ^ 2 / 4 ≤ val (tdH m x) ∧ |val (tdAB m x)| ≤ |val x| ^ 2 / 2 ^ 24 ∧
      |val (tdRest m x) - (Real.exp (val x) - 1 - val x - val (tdH m x) - val (tdAB m x))|
        ≤ |val x| ^ 2 / 2 ^ 86 ∧
      |Real.exp (val x) - 1 - val x - val (tdH m x) - val (tdAB m x)| ≤ |val x| ^ 2 / 2 ^ 37 := by
  obtain ⟨ft, vt⟩ : Fin64 (tdT x) ∧ val (tdT x) = |val x| := by
    have := Mathri.Exp2.absF_spec hx; exact this
  have t0 : 0 < val (tdT x) := by rw [vt]; exact lt_of_lt_of_le (by norm_num) h1
  have hs : ExecFloat.Binary.toNatBits (tdT x) < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign _ ft).2.1 (not_lt.1 h)
    linarith only [this, t0]
  set t := |val x| with htd
  have t0' : 0 < t := by rw [← vt]; exact t0
  have tlo : 1 / 2 ^ 56 ≤ t := h1
  have thi : t ≤ 1 / 2 ^ 38 := h2.le
  have x2 : val x ^ 2 = t ^ 2 := (sq_abs _).symm
  have X0 : 1 / 2 ^ 112 ≤ t ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) tlo 2
    rwa [div_pow, one_pow, ← pow_mul] at this
  have X1 : t ^ 2 ≤ 1 / 2 ^ 76 := by
    have := pow_le_pow_left₀ t0'.le thi 2
    rwa [div_pow, one_pow, ← pow_mul] at this
  have h460 : (2 : ℝ) ^ (-460 : ℤ) ≤ val (tdT x) := by
    have a : (2 : ℝ) ^ (-460 : ℤ) ≤ 2 ^ (-56 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-56 : ℤ) = 1 / 2 ^ 56 by norm_num] at a
    rw [vt]
    exact a.trans tlo
  have h510 : val (tdT x) ≤ 2 ^ (510 : ℤ) := by
    rw [vt]; exact thi.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num)))
  obtain ⟨fa, a0, a1, a2, gb, ga⟩ := hi26_split ft h460 h510
  obtain ⟨M, E, vx, m0, m1, e0, -, -, vh⟩ := hi26_spec ft
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h460)
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast (2 : ℝ) 64]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have le1 : ∀ v : ℝ, |v| ≤ 1 → |v| ≤ 2 ^ (1023 : ℤ) := fun v h =>
    h.trans (le_trans (by norm_num) big)
  change Fin64 (tdA x) at fa
  change 0 ≤ val (tdA x) at a0
  change val (tdA x) ≤ val (tdT x) at a1
  change val (tdT x) - val (tdA x) ≤ val (tdT x) / 2 ^ 25 at a2
  change OnGrid (val (tdT x) - val (tdA x)) at gb
  change OnGrid (val (tdA x) * val (tdA x)) at ga
  change val (tdA x) = _ at vh
  set a := val (tdA x) with had
  rw [vt] at a1 a2 gb
  have t1 : t ≤ 1 := thi.trans (by norm_num)
  obtain ⟨fb, vb⟩ : Fin64 (tdB m x) ∧ val (tdB m x) = t - a := by
    have := subM_exact m ft fa (le1 _ (by
      rw [vt, ← had, abs_le]; constructor <;> linarith only [a0, a1, t1, t0'])) (by rw [vt]; exact gb)
    rw [vt, ← had] at this
    exact this
  set b := t - a with hbd
  have b0 : 0 ≤ b := by linarith only [a1, hbd]
  have b1 : b ≤ t / 2 ^ 25 := a2
  have bt : b ≤ t := by linarith only [a0, hbd]
  have alo : t * (1 - 1 / 2 ^ 25) ≤ a := by linarith only [a2, hbd]
  have a2le : a * a ≤ t ^ 2 := by rw [sq]; exact mul_le_mul a1 a1 a0 t0'.le
  have a2ge : t ^ 2 / 2 ≤ a * a := by
    have h : t * (7 / 8) ≤ a := le_trans (mul_le_mul_of_nonneg_left (by norm_num) t0'.le) alo
    have := mul_le_mul h h (by positivity) a0
    have s0 := sq_nonneg t
    nlinarith only [this, s0]
  obtain ⟨faa, vaa⟩ := mulM_exact m fa fa (le1 _ (by
    rw [← had, abs_of_nonneg (mul_nonneg a0 a0)]; linarith only [a2le, X1])) ga
  rw [← had] at vaa
  obtain ⟨fH, vH⟩ : Fin64 (ExecFloat.Binary.ofNatBits wHalfT : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wHalfT : Binary64) = 1 / 2 := by
    have := of_decodes (w := wHalfT) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  have gh : OnGrid (a * a / 2) := by
    refine onGrid_half ga ?_
    rw [abs_of_nonneg (mul_nonneg a0 a0)]
    refine le_trans ?_ a2ge
    refine le_trans (b := 1 / 2 ^ 113) ?_ (by linarith only [X0])
    rw [show (1 : ℝ) / 2 ^ 113 = 2 ^ (-113 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fh, vhh⟩ : Fin64 (tdH m x) ∧ val (tdH m x) = a * a / 2 := by
    have := mulM_exact m faa fH (le1 _ (by
      rw [vaa, vH, abs_of_nonneg (mul_nonneg (mul_nonneg a0 a0) (by norm_num))]
      linarith only [a2le, X1])) (by rw [vaa, vH, mul_one_div]; exact gh)
    rw [vaa, vH, mul_one_div] at this
    exact this
  have gab : OnGrid (a * b) := ab_onGrid (x := x) vt vx m1 tlo vh hbd
  have abs_ab : a * b ≤ t ^ 2 / 2 ^ 25 := by
    have := mul_le_mul a1 b1 b0 t0'.le
    rwa [← mul_div_assoc, ← sq] at this
  have ab0 : 0 ≤ a * b := mul_nonneg a0 b0
  obtain ⟨fab, vab⟩ : Fin64 (tdAB m x) ∧ val (tdAB m x) = a * b := by
    have := mulM_exact m fa fb (le1 _ (by
      rw [← had, vb, abs_of_nonneg ab0]; linarith only [abs_ab, X1])) (by rw [← had, vb]; exact gab)
    rw [← had, vb] at this
    exact this
  obtain ⟨fr, near, small⟩ := rest_near (m := m) (a := a) (b := b) hx htd ft vt fb vb hbd b0 b1
    tlo thi vhh vab
  refine ⟨ft, vt, hs, fh, fab, fr, ?_, ?_, ?_, ?_, ?_, near, small⟩
  · rw [vhh]; linarith only [mul_nonneg a0 a0]
  · rw [vhh]; linarith only [a2le, sq_nonneg t]
  · rw [vhh]; exact gh
  · rw [vhh]; linarith only [a2ge]
  · rw [vab, abs_of_nonneg ab0]; linarith only [abs_ab, X0]

end

end Mathri.Exp.NoFmaAlt
