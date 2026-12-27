/-
The two endings of the correctly rounded `atan2f` and `atan2pif` of the caller's mode
(`Mathri.Atan2.F32.AnyMode.CrFn`), on a `t` within its error of the angle: `zivM` rounds `s (t - d)`
and `s (t + d)` and is NaN where they differ (`zivM_spec`); `zivPiM` also decides the values of
`atan2pi` next to `1/2` and `1`, where their side is known (`zivPiM_spec`).
-/
module

public import Mathri.Atan2.F32.AnyMode.Ziv
public import Mathri.F32.Directed
public import Mathri.F64.ModeRound
public import Mathri.F32.CellNeg
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Word
import Mathri.F32.EFT
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf nan32)
open Mathri.Atan (atKIR atKFmaIR ofWM ofWM_spec wOne wPI2 wPI wOne_spec)
open Mathri.Atan.F32.Data (W)

set_option exponentiation.threshold 2000

/-! ## The ending -/

/-- `2^-45`. -/
def wE45 : ℕ := 0x3d20000000000000

/-- `t - d` and `t + d`, `d = 2^-45 t + e`, with the sign `s`, rounded to binary32. -/
def dM (m : Mode) (t e : Binary64) : Binary64 := add64M m (mul64M m t (f64w wE45)) e

def loM (m : Mode) (s t e : Binary64) : Binary32 := rndM m (mul64M m (sub64M m t (dM m t e)) s)

def hiM (m : Mode) (s t e : Binary64) : Binary32 := rndM m (mul64M m (add64M m t (dM m t e)) s)

/-- `1/2 - 2^-31`, `1/2 + 2^-31`, `1 - 2^-31`. -/
def wHm : ℕ := 0x3fdfffffff800000
def wHp : ℕ := 0x3fe0000000400000
def wOm : ℕ := 0x3fefffffffc00000

/-- A float on the side of `1/2` or `1` of `atan2pi`, for the quadrant. -/
def repM (xpos inv : Bool) : Binary64 :=
  if inv then (if xpos then f64w wHm else f64w wHp) else f64w wOm

/-- The common value of the two ends, NaN where they differ. A tiny `t` is decided too: its value
is tiny and inexact, so the underflow that an end raises is owed. -/
def zivM (m : Mode) (s t e : Binary64) : Binary32 :=
  if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (loM m s t e)) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (hiM m s t e)) then loM m s t e
  else nan32

/-- `atan2pi` next to `1/2` or `1` rounds like `rep`; else `zivM`. -/
def zivPiM (m : Mode) (s rep t e : Binary64) : Binary32 :=
  if mul64M m (sub64M m t rep) (sub64M m t rep) < f64w wT60 then rndM m (mul64M m rep s)
  else zivM m s t e

/-- `rep` and `X` are strictly on one side of `1/2` or of `1`. -/
def Side (rep X : ℝ) : Prop :=
  rep = 1 / 2 - 1 / 2 ^ 31 ∧ X < 1 / 2 ∨ rep = 1 / 2 + 1 / 2 ^ 31 ∧ 1 / 2 < X ∨
    rep = 1 - 1 / 2 ^ 31 ∧ X < 1

theorem dec {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    Fin64 (f64w w) ∧ val (f64w w) = q := of_decodes h

private theorem e45_spec : Fin64 (f64w wE45) ∧ val (f64w wE45) = 1 / 2 ^ 45 := by
  obtain ⟨f, v⟩ := dec (w := wE45) (q := 1 / 2 ^ 45) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem eta_small : (η : ℝ) ≤ 1 / 2 ^ 900 := by
  unfold η
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- A sign: `±1`. -/
def Sgn (s : Binary64) : Prop := Fin64 s ∧ (val s = 1 ∨ val s = -1)

theorem maxR_ge : (16 : ℝ) ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

theorem rndM_roundAt (m : Mode) {a : Binary64} (ha : Fin64 a) (h : |val a| ≤ F32.maxR) :
    F32.val (rndM m a) = Model.roundAt F32.fmt (val a) m := by
  obtain ⟨-, h2⟩ := Model.cast_finite_roundAt F32.fmt_ieee m ha h
  unfold rndM F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

/-- A product with a sign is exact. -/
theorem mul_sign (m : Mode) {a s : Binary64} (fa : Fin64 a) (ha : |val a| ≤ 16) (hs : Sgn s) :
    Fin64 (mul64M m a s) ∧ val (mul64M m a s) = val a * val s := by
  have g : OnGrid (val a * val s) := by
    rcases hs.2 with e | e <;> rw [e]
    · rw [mul_one]; exact onGrid_val fa
    · rw [mul_neg_one]; exact onGrid_neg (onGrid_val fa)
  have sb : |val a * val s| ≤ 2 ^ (1023 : ℤ) := by
    have : |val s| = 1 := by rcases hs.2 with e | e <;> rw [e] <;> norm_num
    rw [abs_mul, this, mul_one]
    exact ha.trans (le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  exact mulM_exact m fa hs.1 sb g

/-- **A bracket, signed**: where `b₁ ≤ v ≤ b₂` and `rnd` of `s·b₁` and `s·b₂` agree, that is the
rounding of `s·v`. -/
theorem sign_bracket (m : Mode) {b1 b2 s : Binary64} (f1 : Fin64 b1) (f2 : Fin64 b2)
    (hs : Sgn s) {v : ℝ} (p1 : 0 < val b1) (l : val b1 ≤ v) (u : v ≤ val b2)
    (top : val b2 ≤ 16)
    (eq : rndM m (mul64M m b1 s) = rndM m (mul64M m b2 s)) :
    F32.IsRound m (val s * v) (rndM m (mul64M m b1 s)) := by
  have v0 : 0 < v := p1.trans_le l
  have p2 : 0 < val b2 := v0.trans_le u
  have m1 : val b1 ≤ 16 := l.trans (u.trans top)
  obtain ⟨g1, w1⟩ := mul_sign m f1 (by rw [abs_of_pos p1]; exact m1) hs
  obtain ⟨g2, w2⟩ := mul_sign m f2 (by rw [abs_of_pos p2]; exact top) hs
  have b1' : |val (mul64M m b1 s)| ≤ F32.maxR := by
    refine le_trans ?_ maxR_ge
    rcases hs.2 with e | e <;> rw [w1, e] <;> simpa [abs_of_pos p1] using m1
  have b2' : |val (mul64M m b2 s)| ≤ F32.maxR := by
    refine le_trans ?_ maxR_ge
    rcases hs.2 with e | e <;> rw [w2, e] <;> simpa [abs_of_pos p2] using top
  have r1 := rndM_roundAt m g1 b1'
  have r2 := rndM_roundAt m g2 b2'
  rw [eq] at r1
  have same := r1.symm.trans r2
  rcases hs.2 with e | e
  · rw [w1, w2, e, mul_one, mul_one] at same
    rw [e, mul_one] at w1
    rw [e, one_mul]
    refine F64.rndM_isRound m g1 (w1.symm ▸ p1) (w1.symm ▸ m1.trans maxR_ge) v0 ?_
    rw [w1]
    refine le_antisymm (Model.roundAt_mono F32.fmt l m) ?_
    rw [same]
    exact Model.roundAt_mono F32.fmt u m
  · rw [w1, w2, e, mul_neg_one, mul_neg_one] at same
    rw [e, mul_neg_one] at w1
    rw [e, neg_one_mul]
    refine F64.rndM_isRound_neg m g1 (w1.symm ▸ neg_neg_of_pos p1)
      (w1.symm ▸ neg_le_neg (m1.trans maxR_ge)) (neg_neg_of_pos v0) ?_
    rw [w1]
    refine le_antisymm ?_ (Model.roundAt_mono F32.fmt (neg_le_neg l) m)
    rw [same]
    exact Model.roundAt_mono F32.fmt (neg_le_neg u) m

private theorem bits_inj {a b : Binary32}
    (h : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits b)) : a = b := by
  have h' := congrArg BitVec.toNat h
  rw [Mathri.F32.word32_toNat, Mathri.F32.word32_toNat] at h'
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b, h']

theorem eta_tiny : (η : ℝ) ≤ 1 / 2 ^ 1070 := by
  unfold η
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **The bracket** `t - d ≤ X ≤ t + d` of the ending, in any mode. -/
theorem bracket_spec (m : Mode) {t e : Binary64} (ft : Fin64 t) (fe : Fin64 e) {X : ℝ}
    (h : |val t - X| ≤ val t / 2 ^ 47 + val e / 2) (e0 : 0 ≤ val e) (e1 : val e ≤ 1 / 2 ^ 46)
    (et : val e ≤ val t * (8 / 10)) (t4 : val t ≤ 4) (tl : 1 / 2 ^ 310 ≤ val t) :
    Fin64 (sub64M m t (dM m t e)) ∧ Fin64 (add64M m t (dM m t e)) ∧
      val t / 16 ≤ val (sub64M m t (dM m t e)) ∧ val (sub64M m t (dM m t e)) ≤ X ∧
      X ≤ val (add64M m t (dM m t e)) ∧ val (add64M m t (dM m t e)) ≤ 16 := by
  obtain ⟨f45, v45⟩ := e45_spec
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have t0 : 0 < val t := lt_of_lt_of_le (by positivity) tl
  have eq : (η : ℝ) ≤ val t / 2 ^ 700 := by
    refine eta_tiny.trans (le_trans ?_ (div_le_div_of_nonneg_right tl (by positivity)))
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have e9 : (0 : ℝ) ≤ η := by positivity
  obtain ⟨p, hp⟩ : ∃ p, p = val t * (1 / 2 ^ 45) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have pt : p = val t / 2 ^ 45 := by rw [hp]; ring
  -- the product
  obtain ⟨fm, em⟩ := mulM_err m ft f45 (by
    rw [v45, ← hp, abs_of_pos p0]
    exact le_trans (show p ≤ 1 by rw [pt]; linarith only [t4, t0])
      (one_le_zpow₀ (by norm_num) (by norm_num)))
  change Fin64 (mul64M m t (f64w wE45)) at fm
  change |val (mul64M m t (f64w wE45)) - _| ≤ _ at em
  rw [v45, ← hp, abs_of_pos p0, hu] at em
  generalize hM : mul64M m t (f64w wE45) = M at *
  have em' := abs_le.1 em
  have Mb : p * (1 - 1 / 2 ^ 50) ≤ val M ∧ val M ≤ p * (1 + 1 / 2 ^ 50) := by
    have h2 : 2 * (η : ℝ) ≤ p / 2 ^ 600 := by
      rw [pt]
      generalize (η : ℝ) = h at eq ⊢
      linarith only [eq, t0]
    generalize (η : ℝ) = h at em' h2
    norm_num at em' h2 ⊢
    constructor <;> linarith only [em'.1, em'.2, h2, p0]
  have M0 : 0 < val M := lt_of_lt_of_le (mul_pos p0 (by norm_num)) Mb.1
  -- the sum `d`
  have sM : |val M + val e| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_pos (by linarith only [M0, e0])]
    refine le_trans ?_ (one_le_zpow₀ (by norm_num) (by norm_num : (0 : ℤ) ≤ 1023))
    have := Mb.2
    norm_num at this e1
    linarith only [this, e1, pt, t4, t0]
  obtain ⟨fd, ed⟩ := addM_err m fm fe sM
  change Fin64 (add64M m M e) at fd
  change |val (add64M m M e) - _| ≤ _ at ed
  rw [abs_of_pos (show 0 < val M + val e by linarith only [M0, e0]), hu] at ed
  have dD : dM m t e = add64M m M e := by unfold dM; rw [hM]
  rw [dD]
  generalize add64M m M e = D at *
  have ed' := abs_le.1 ed
  have Db : (p + val e) * (1 - 1 / 2 ^ 48) ≤ val D ∧ val D ≤ (p + val e) * (1 + 1 / 2 ^ 48) := by
    have h2 : 2 * (η : ℝ) ≤ p / 2 ^ 600 := by
      rw [pt]
      generalize (η : ℝ) = h at eq ⊢
      linarith only [eq, t0]
    generalize (η : ℝ) = h at ed' h2
    norm_num at ed' h2 Mb ⊢
    constructor <;> linarith only [ed'.1, ed'.2, h2, p0, e0, Mb.1, Mb.2]
  have D0 : 0 < val D := lt_of_lt_of_le (mul_pos (by linarith only [p0, e0]) (by norm_num)) Db.1
  have Dt : val D ≤ val t * (81 / 100) := by
    have := Db.2
    rw [pt] at this
    norm_num at this
    linarith only [this, et, t0, e0]
  -- the two ends
  have sb : ∀ z : ℝ, 0 ≤ z → z ≤ 8 → |z| ≤ 2 ^ (1023 : ℤ) := by
    intro z z0 z8
    rw [abs_of_nonneg z0]
    exact z8.trans (le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ (3 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fl, el⟩ := subM_err m ft fd (sb _ (by linarith only [Dt, t0])
    (by linarith only [t4, D0]))
  change Fin64 (sub64M m t D) at fl
  change |val (sub64M m t D) - _| ≤ _ at el
  obtain ⟨fh, eh⟩ := addM_err m ft fd (sb _ (by linarith only [t0, D0])
    (by linarith only [t4, Dt, t0]))
  change Fin64 (add64M m t D) at fh
  change |val (add64M m t D) - _| ≤ _ at eh
  rw [abs_of_pos (show 0 < val t - val D by linarith only [Dt, t0]), hu] at el
  rw [abs_of_pos (show 0 < val t + val D by linarith only [D0, t0]), hu] at eh
  have h2 : 2 * (η : ℝ) ≤ val t / 2 ^ 600 := by
    generalize (η : ℝ) = h at eq ⊢
    linarith only [eq, t0]
  generalize (η : ℝ) = w at el eh h2
  generalize sub64M m t D = L at *
  generalize add64M m t D = H at *
  have el' := abs_le.1 el
  have eh' := abs_le.1 eh
  have h' := abs_le.1 h
  have Dl : val t / 2 ^ 46 + val e / 2 + val t / 2 ^ 47 ≤ val D - val t / 2 ^ 50 := by
    have := Db.1
    rw [pt] at this
    norm_num at this ⊢
    linarith only [this, e0, t0]
  have Lle : val L ≤ X := by
    norm_num at el' h' Dl h2 ⊢
    linarith only [el'.2, h'.2, Dl, h2, D0, t0]
  have Hge : X ≤ val H := by
    norm_num at eh' h' Dl h2 ⊢
    linarith only [eh'.1, h'.1, Dl, h2, D0, Dt, t0]
  have L0 : val t / 16 ≤ val L := by
    norm_num at el' h2 ⊢
    linarith only [el'.1, h2, D0, Dt, t0]
  have H16 : val H ≤ 16 := by
    norm_num at eh' h2 ⊢
    linarith only [eh'.2, h2, Dt, t4, t0]
  exact ⟨fl, fh, L0, Lle, Hge, H16⟩

/-- **The ending**: NaN, or `s·X` rounded in `m`. -/
theorem zivM_spec (m : Mode) {s t e : Binary64} (hs : Sgn s) (ft : Fin64 t) (fe : Fin64 e) {X : ℝ}
    (h : |val t - X| ≤ val t / 2 ^ 47 + val e / 2) (e0 : 0 ≤ val e) (e1 : val e ≤ 1 / 2 ^ 46)
    (et : val e ≤ val t * (8 / 10)) (t4 : val t ≤ 4) (tl : 1 / 2 ^ 310 ≤ val t) :
    ExecFloat.Binary.isNaN (zivM m s t e) = true ∨ F32.IsRound m (val s * X) (zivM m s t e) := by
  unfold zivM
  split_ifs with same
  swap
  · exact .inl Mathri.F32.nan32_isNaN
  right
  have eqr := bits_inj same
  obtain ⟨fl, fh, L0, Lle, Hge, H16⟩ := bracket_spec m ft fe h e0 e1 et t4 tl
  unfold loM hiM at eqr
  unfold loM
  exact sign_bracket m fl fh hs
    (lt_of_lt_of_le (div_pos (lt_of_lt_of_le (by positivity) tl) (by norm_num)) L0) Lle Hge H16 eqr

/-- **A cell of the 25-bit grid, signed**: `a` and `v` strictly inside one cell round alike. -/
private theorem sign_cell (m : Mode) (n : ℕ) {a s : Binary64} (fa : Fin64 a) (hs : Sgn s)
    (a1 : F32.g25 n < val a) (a2 : val a < F32.g25 (n + 1)) (am : val a ≤ 16) {v : ℝ}
    (v1 : F32.g25 n < v) (v2 : v < F32.g25 (n + 1)) :
    F32.IsRound m (val s * v) (rndM m (mul64M m a s)) := by
  have g0 : 0 ≤ F32.g25 n := by unfold F32.g25; split_ifs <;> positivity
  have a0 : 0 < val a := g0.trans_lt a1
  have v0 : 0 < v := g0.trans_lt v1
  have am' := am.trans maxR_ge
  obtain ⟨fp, vp⟩ := mul_sign m fa (by rw [abs_of_pos a0]; exact am) hs
  have ab : |val (mul64M m a s)| = val a := by
    rcases hs.2 with e | e <;> rw [vp, e] <;> simp [abs_of_pos a0]
  have vb : |val s * v| = v := by
    rcases hs.2 with e | e <;> rw [e] <;> simp [abs_of_pos v0]
  refine F32.isRound_of_cell_closed_signed m n fp ?_ ?_ (ab.symm ▸ am') (ab.symm ▸ a1.le)
    (ab.symm ▸ a2.le) (fun h => absurd (h.trans ab) a1.ne)
    (fun h => absurd (ab.symm.trans h) a2.ne) (vb.symm ▸ v1) (vb.symm ▸ v2)
  · exact fun h => by rw [h, abs_zero] at ab; exact a0.ne ab
  · rcases hs.2 with e | e <;> rw [vp, e]
    · rw [mul_one, one_mul]; exact iff_of_false (not_lt.2 a0.le) (not_lt.2 v0.le)
    · rw [mul_neg_one, neg_one_mul]; exact iff_of_true (neg_neg_of_pos a0) (neg_neg_of_pos v0)

/-- **Next to `rep`**, where `(t - rep)²` rounds below `2^-60`. -/
theorem near_abs (m : Mode) {r t : Binary64} (fr : Fin64 r) (ft : Fin64 t)
    (r1 : 1 / 4 ≤ val r ∧ val r ≤ 1) (t0 : 0 ≤ val t) (t4 : val t ≤ 4)
    (c : mul64M m (sub64M m t r) (sub64M m t r) < f64w wT60) :
    |val t - val r| < 1 / 2 ^ 29 + 1 / 2 ^ 48 := by
  obtain ⟨f60, v60⟩ : Fin64 (f64w wT60) ∧ val (f64w wT60) = 1 / 2 ^ 60 := by
    obtain ⟨f, v⟩ := dec (w := wT60) (q := 1 / 2 ^ 60) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have big : ∀ z : ℝ, |z| ≤ 32 → |z| ≤ 2 ^ (1023 : ℤ) := fun z hz =>
    hz.trans (le_trans (by norm_num : (32 : ℝ) ≤ 2 ^ (5 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have dt : |val t - val r| ≤ 8 := by
    rw [abs_le]; constructor <;> linarith only [t0, t4, r1.1, r1.2]
  obtain ⟨fd, ed⟩ := subM_err m ft fr (big _ (dt.trans (by norm_num)))
  change Fin64 (sub64M m t r) at fd
  change |val (sub64M m t r) - _| ≤ _ at ed
  rw [hu] at ed
  have eta : (η : ℝ) ≤ 1 / 2 ^ 900 := eta_small
  generalize hD : sub64M m t r = D at *
  have db : |val D| ≤ 9 := by
    have a := abs_sub_abs_le_abs_sub (val D) (val t - val r)
    have e9 := eta
    generalize (η : ℝ) = w at ed e9
    norm_num at ed e9 dt
    linarith only [a, ed, e9, dt]
  have dd : |val D * val D| ≤ 81 := by
    rw [abs_mul]
    exact (mul_le_mul db db (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fm, em⟩ := mulM_err m fd fd (le_trans (dd.trans (by norm_num : (81 : ℝ) ≤ 2 ^ (7 : ℤ)))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  change Fin64 (mul64M m D D) at fm
  change |val (mul64M m D D) - _| ≤ _ at em
  rw [hu, abs_mul_self] at em
  have c' := (lt_iff fm f60).1 c
  rw [v60] at c'
  have small : |val D| < 1 / 2 ^ 29 := by
    by_contra g
    have g' := not_lt.1 g
    have sq : 1 / 2 ^ 58 ≤ val D * val D := by
      have := mul_le_mul g' g' (by positivity) (abs_nonneg _)
      rw [abs_mul_abs_self] at this
      norm_num at this ⊢; exact this
    have e9 := eta
    generalize (η : ℝ) = w at em e9
    have a := (abs_le.1 em).1
    norm_num at a e9 sq c'
    linarith only [a, e9, sq, c']
  have tr : |val t - val r| < 1 / 2 ^ 29 + 1 / 2 ^ 48 := by
    have a := abs_add_le (val D) (-(val D - (val t - val r)))
    rw [show val D + -(val D - (val t - val r)) = val t - val r by ring, abs_neg] at a
    have e9 := eta
    generalize (η : ℝ) = w at ed e9
    norm_num at ed e9 dt small ⊢
    linarith only [a, ed, e9, dt, small]
  exact tr

/-- **The ending of `atan2pi`**: NaN, or `s·X` rounded in `m`. -/
theorem zivPiM_spec (m : Mode) {s r t e : Binary64} (hs : Sgn s) (fr : Fin64 r) (ft : Fin64 t)
    (fe : Fin64 e) {X : ℝ} (side : Side (val r) X) (h : |val t - X| ≤ val t / 2 ^ 47 + val e / 2)
    (e0 : 0 ≤ val e) (e1 : val e ≤ 1 / 2 ^ 46) (et : val e ≤ val t * (8 / 10)) (t4 : val t ≤ 4)
    (tl : 1 / 2 ^ 310 ≤ val t) :
    ExecFloat.Binary.isNaN (zivPiM m s r t e) = true ∨
      F32.IsRound m (val s * X) (zivPiM m s r t e) := by
  unfold zivPiM
  split_ifs with c
  swap
  · exact zivM_spec m hs ft fe h e0 e1 et t4 tl
  right
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have r1 : 1 / 4 ≤ val r ∧ val r ≤ 1 := by
    rcases side with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] <;> norm_num
  have t0 : 0 ≤ val t := by linarith only [e0, et]
  have tr := near_abs m fr ft r1 t0 t4 c
  have Xt : |val t - X| ≤ 1 / 2 ^ 44 := by
    refine h.trans ?_
    norm_num at e1 ⊢
    linarith only [e1, t4]
  have aX := abs_le.1 Xt
  have atr := abs_lt.1 tr
  have r16 : val r ≤ 16 := r1.2.trans (by norm_num)
  have g1 : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
  have g1' : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by unfold F32.g25; norm_num
  have gh : F32.g25 (126 * 2 ^ 24 - 1) = 1 / 2 - 1 / 2 ^ 26 := by unfold F32.g25; norm_num
  have gh' : F32.g25 (126 * 2 ^ 24 - 1 + 1) = 1 / 2 := by unfold F32.g25; norm_num
  have gp : F32.g25 (126 * 2 ^ 24) = 1 / 2 := by unfold F32.g25; norm_num
  have gp' : F32.g25 (126 * 2 ^ 24 + 1) = 1 / 2 + 1 / 2 ^ 25 := by unfold F32.g25; norm_num
  rcases side with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩
  · refine sign_cell m (126 * 2 ^ 24 - 1) fr hs ?_ ?_ r16 ?_ ?_
    · rw [gh, a]; norm_num
    · rw [gh', a]; norm_num
    · rw [gh]; rw [a] at atr; norm_num at aX atr ⊢; linarith only [aX.2, atr.1]
    · rw [gh']; exact x
  · refine sign_cell m (126 * 2 ^ 24) fr hs ?_ ?_ r16 ?_ ?_
    · rw [gp, a]; norm_num
    · rw [gp', a]; norm_num
    · rw [gp]; exact x
    · rw [gp']; rw [a] at atr; norm_num at aX atr ⊢; linarith only [aX.1, atr.2]
  · refine sign_cell m (127 * 2 ^ 24 - 1) fr hs ?_ ?_ r16 ?_ ?_
    · rw [g1, a]; norm_num
    · rw [g1', a]; norm_num
    · rw [g1]; rw [a] at atr; norm_num at aX atr ⊢; linarith only [aX.2, atr.1]
    · rw [g1']; exact x

end Mathri.Atan2.Any
