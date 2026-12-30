/-
The computed `R = h + l` and `R'` of a row of Airy's functions, on a box of the place `w` (`airI_ok`): both are functions of the double `w` alone.
-/
module

public import Mathri.Special.BesselN.F64.FitAirD
public import Mathri.Special.BesselN.F64.ZmErr
public import Mathri.Special.BesselN.F64.TurnFn
import Mathri.Special.BesselN.F64.LomErr
import Mathri.F64.Quick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.SL (word)
open Mathri.Special.RiemannZeta (wz wordsOK)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- The doubles `2`, `3`, …, `13`. -/
def kW : List ℕ := [0x4000000000000000, 0x4008000000000000, 0x4010000000000000, 0x4014000000000000, 0x4018000000000000, 0x401c000000000000, 0x4020000000000000,
  0x4022000000000000, 0x4024000000000000, 0x4026000000000000, 0x4028000000000000, 0x402a000000000000]

/-- The products of the constants and the coefficients. -/
def kM : List ℕ → List Binary64 → List Binary64
  | k :: ks, c :: cs => dw k * c :: kM ks cs
  | _, _ => []

def arD (b : Bool) (T : List Binary64) (w : Binary64) : Binary64 := maD b w (horD b (kM kW (T.drop 4)) w) (T.getD 2 w)

def arV (b : Bool) (T : List Binary64) (w : Binary64) : Binary64 × Binary64 := t2s (T.getD 0 w) (prdD b w (T.getD 2 w)).1

def arL (b : Bool) (T : List Binary64) (w : Binary64) : Binary64 :=
  maD b (w * w) (horD b (T.drop 4) w) ((prdD b w (T.getD 2 w)).2 + maD b w (T.getD 3 w) (T.getD 1 w) + (arV b T w).2)

/-- A sum. -/
def addI (K : ℕ) (a b : IV) : Option IV :=
  if mg (a.lo + b.lo) (a.hi + b.hi) + (a.e + b.e) ≤ 2 ^ (K + 900) then
    some ⟨a.lo + b.lo, a.hi + b.hi, a.e + b.e + rdI (mg (a.lo + b.lo) (a.hi + b.hi) + (a.e + b.e))⟩ else none

theorem mg_bd {l h : ℤ} {x : ℝ} (h1 : (l : ℝ) ≤ x) (h2 : x ≤ h) : |x| ≤ mg l h := by
  unfold mg
  have a1 : -((max l.natAbs h.natAbs : ℕ) : ℝ) ≤ l := by exact_mod_cast (show -((max l.natAbs h.natAbs : ℕ) : ℤ) ≤ l by omega)
  have a2 : (h : ℝ) ≤ ((max l.natAbs h.natAbs : ℕ) : ℝ) := by
    have := (Int.cast_le (R := ℝ)).2 (show h ≤ ((max l.natAbs h.natAbs : ℕ) : ℤ) by omega)
    rwa [Int.cast_natCast] at this
  exact abs_le.2 ⟨a1.trans h1, h2.trans a2⟩

theorem addI_ok {K : ℕ} (hK : K ≤ 1000) {a c r : IV} (H : addI K a c = some r) {v w : Binary64} {X Y : ℝ} (ha : a.Good K v X) (hc : c.Good K w Y) :
    r.Good K (v + w) (X + Y) := by
  have K0 : (0 : ℝ) < 2 ^ K := by positivity
  unfold addI at H
  split at H
  case isFalse => simp at H
  rename_i hM
  simp only [Option.some.injEq] at H; subst H
  have e1 : ((a.lo + c.lo : ℤ) : ℝ) ≤ (X + Y) * 2 ^ K := by push_cast; linarith only [ha.lo, hc.lo]
  have e2 : (X + Y) * 2 ^ K ≤ ((a.hi + c.hi : ℤ) : ℝ) := by push_cast; linarith only [ha.hi, hc.hi]
  have e3 : |val v + val w - (X + Y)| * 2 ^ K ≤ a.e + c.e := by
    have := mul_le_mul_of_nonneg_right (abs_add_le (val v - X) (val w - Y)) K0.le
    rw [show val v - X + (val w - Y) = val v + val w - (X + Y) by ring, add_mul] at this
    exact this.trans (add_le_add ha.e hc.e)
  have mx := mg_bd e1 e2
  rw [abs_mul, abs_of_pos K0] at mx
  have m : |val v + val w| * 2 ^ K ≤ (mg (a.lo + c.lo) (a.hi + c.hi) + (a.e + c.e) : ℕ) := by
    have := mul_le_mul_of_nonneg_right (abs_add_le (val v + val w - (X + Y)) (X + Y)) K0.le
    rw [sub_add_cancel, add_mul] at this; push_cast; linarith only [this, mx, e3]
  have A : |val v + val w| ≤ 2 ^ 1000 := by
    have a : ((mg (a.lo + c.lo) (a.hi + c.hi) + (a.e + c.e) : ℕ) : ℝ) ≤ 2 ^ (K + 900) := by exact_mod_cast hM
    rw [pow_add, mul_comm ((2 : ℝ) ^ K)] at a
    exact (le_of_mul_le_mul_right (m.trans a) K0).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f, hv, -⟩ := op_add ha.fin hc.fin A
  refine ⟨f, e1, e2, ?_⟩
  have r := rdI_ok hK m
  have t := mul_le_mul_of_nonneg_right (abs_add_le (Model.roundAt fmt (val v + val w) - (val v + val w)) (val v + val w - (X + Y))) K0.le
  rw [sub_add_sub_cancel, ← hv, add_mul] at t
  rw [← hv] at r
  push_cast at r ⊢
  linarith only [t, r, e3]

/-- The words of a row and the coefficients of the derivative. -/
structure AirC where
  T : List IV
  E : List IV
  deriving DecidableEq

def kI : List ℕ → List IV → Option (List IV)
  | k :: ks, c :: cs => (mulI 128 (wI 128 k) c).bind fun r => (kI ks cs).bind fun l => some (r :: l)
  | _, _ => some []

/-- What a box gives: the range of `R`, a bound of `h`, `l` and `R'`; units of `2^-128`. -/
structure AirB where
  lo : ℤ
  hi : ℤ
  H : ℕ
  l : IV
  D : IV

def airI (b : Bool) (C : AirC) (x : IV) : Option AirB :=
  match C.T with
  | t0 :: t1 :: t2 :: t3 :: cs =>
    (mulI 128 x t2).bind fun q => (addI 128 t0 q).bind fun s =>
    (horI b 128 cs x).bind fun P => (horI b 128 C.E x).bind fun Q => (maI b 128 x Q t2).bind fun D => (maI b 128 x t3 t1).bind fun m =>
      (addI 128 ⟨-(q.e + 1 : ℕ), (q.e + 1 : ℕ), 0⟩ m).bind fun m => (addI 128 m ⟨-(s.e + q.e : ℕ), (s.e + q.e : ℕ), 0⟩).bind fun m =>
        (sqI 128 x).bind fun y => (maI b 128 y P m).bind fun l =>
          some ⟨s.lo + l.lo - (s.e + 2 * q.e + 2 : ℕ), s.hi + l.hi + (s.e + 2 * q.e + 2 : ℕ), mg s.lo s.hi + s.e, l, D.lo + t3.lo, D.hi + t3.hi, D.e + mg t3.lo t3.hi⟩
  | _ => none

/-- The rows as intervals. -/
def airC (i : ℕ) : Option AirC :=
  if wordsOK 128 (airRow i) ((airRow i).map (wz 128)) && Nat.beq (airRow i).length 16 && (airRow i).all fun w => Nat.ble (mg (wz 128 w) (wz 128 w)) (2 ^ 139) then
    let T := (airRow i).map (wI 128)
    (kI kW (T.drop 4)).map fun E => ⟨T, E⟩
  else none

private theorem ex16 {ws : List ℕ} (h : ws.length = 16) : ∃ a0 a1 a2 a3 cs, ws = a0 :: a1 :: a2 :: a3 :: cs ∧ cs.length = 12 := by
  rcases ws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, cs⟩⟩⟩⟩ <;> simp at h
  exact ⟨a0, a1, a2, a3, cs, rfl, h⟩

/-- `Σ kⱼ·cⱼ·wʲ`. -/
noncomputable def kR : List ℕ → List ℝ → List ℝ
  | k :: ks, c :: cs => val (dw k) * c :: kR ks cs
  | _, _ => []

private theorem kI_good : ∀ {ks : List ℕ} {cs E : List IV} {vs : List Binary64} {Xs : List ℝ}, kI ks cs = some E → GoodL 128 cs vs Xs →
    (ks.all fun k => decodes k (mkRat (wz 128 k) (2 ^ 128))) = true → GoodL 128 E (kM ks vs) (kR ks Xs)
  | [], _, _, _, _, h, _, _ => by simp only [kI, Option.some.injEq] at h; subst h; trivial
  | _ :: _, [], _, [], [], h, _, _ => by simp only [kI, Option.some.injEq] at h; subst h; trivial
  | k :: ks, c :: cs, E, v :: vs, X :: Xs, h, g, d => by
    simp only [kI, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r, h1, l, h2, rfl⟩ := h
    simp only [List.all_cons, Bool.and_eq_true] at d
    exact ⟨mulI_ok (by norm_num) h1 (wI_good d.1) g.1, kI_good h2 g.2 d.2⟩

private theorem kW_ok : (kW.all fun k => decodes k (mkRat (wz 128 k) (2 ^ 128))) = true := by decide +kernel

/-- `ks` are the doubles `j`, `j + 1`, …. -/
private def Sq : ℕ → List ℕ → Prop
  | _, [] => True
  | j, k :: ks => val (dw k) = j ∧ Sq (j + 1) ks

private theorem kW_val : Sq 2 kW := by
  have h : ∀ {w j : ℕ}, decodes w (j : ℚ) = true → val (dw w) = j := fun h => by rw [dw, (of_decodes h).2, Rat.cast_natCast]
  exact ⟨h (by decide +kernel), h (by decide +kernel), h (by decide +kernel), h (by decide +kernel), h (by decide +kernel), h (by decide +kernel), h (by decide +kernel),
    h (by decide +kernel), h (by decide +kernel), h (by decide +kernel), h (by decide +kernel), h (by decide +kernel), trivial⟩

private theorem kR_ev (x : ℝ) : ∀ (ks cs : List ℕ) (j : ℕ), Sq j ks → cs.length = ks.length → wordsOK 128 cs (cs.map (wz 128)) = true →
    Mathri.Poly.ev (Mathri.Poly.derivFrom j (cs.map (wz 128))) x = 2 ^ 128 * pvR (kR ks (cs.map fun w => val (dw w))) x
  | [], [], _, _, _, _ => by simp [Mathri.Poly.derivFrom, Mathri.Poly.ev, kR, pvR]
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | k :: ks, c :: cs, j, s, h, w => by
    simp only [List.map_cons, wordsOK, Bool.and_eq_true] at w
    have v : val (dw c) * 2 ^ 128 = (wz 128 c : ℤ) := le_antisymm (wI_good w.1).hi (wI_good w.1).lo
    simp only [List.map_cons, Mathri.Poly.derivFrom, Mathri.Poly.ev, kR, pvR, kR_ev x ks cs (j + 1) s.2 (by simpa using h) w.2, s.1]
    push_cast
    rw [← v]; ring

private theorem mrg_zero : ∀ P : List ℤ, mrg 0 P = P
  | [] => rfl
  | a :: l => by
    rw [mrg, mrg_zero l]
    intro _ _ _ h; omega

/-- **A box.** -/
theorem airI_ok {b : Bool} {i : ℕ} {C : AirC} (hC : airC i = some C) {x : IV} {r : AirB} (h : airI b C x = some r) {w : Binary64} (hw : x.Good 128 w (val w)) (hw1 : |val w| ≤ 1) :
    let T := (airRow i).map dw
    Fin64 (arV b T w).1 ∧ |val (arV b T w).1| * 2 ^ 128 ≤ r.H ∧ Fin64 (arL b T w) ∧ |val (arL b T w)| * 2 ^ 128 ≤ mg r.l.lo r.l.hi + r.l.e ∧
      |val (arV b T w).1 + val (arL b T w) - rv 2 (airRow i) (val w)| * 2 ^ 128 ≤ r.l.e + 1 ∧
      r.lo ≤ rv 2 (airRow i) (val w) * 2 ^ 128 ∧ rv 2 (airRow i) (val w) * 2 ^ 128 ≤ r.hi ∧ r.D.Good 128 (arD b T w) (rD i (val w)) := by
  rw [airC] at hC
  split at hC
  case isFalse => simp at hC
  rename_i hW
  rw [Bool.and_eq_true, Bool.and_eq_true] at hW
  obtain ⟨⟨hW, hl⟩, hm⟩ := hW
  obtain ⟨a0, a1, a2, a3, cs, e, hc⟩ := ex16 (Nat.eq_of_beq_eq_true hl)
  simp only [Option.map_eq_some_iff] at hC
  obtain ⟨E, hE, rfl⟩ := hC
  have hrD : rD i (val w) = Mathri.Poly.ev (Mathri.Poly.deriv (mrg 2 ((airRow i).map (wz 128)))) (val w) / 2 ^ 128 := rfl
  rw [e] at hE h hW hrD hm ⊢
  simp only [List.map_cons, List.drop_succ_cons, List.drop_zero] at hE
  simp only [airI, List.map_cons, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨q, hq, s, hs, P, hP, Q, hQ, D, hD, m1, h1, m2, h2, m3, h3, y, hy, l, hl', rfl⟩ := h
  simp only [List.map_cons, wordsOK, Bool.and_eq_true] at hW
  obtain ⟨w0, w1, w2, w3, wc⟩ := hW
  have g0 := wI_good w0; have g1 := wI_good w1; have g2 := wI_good w2; have g3 := wI_good w3
  have gc := goodL_of wc
  have k : (128 : ℕ) ≤ 1000 := by norm_num
  have p : (0 : ℝ) < 2 ^ 128 := by positivity
  have gq := mulI_ok k hq hw g2
  have gs := addI_ok k hs g0 gq
  have gP := horI_good k hP gc hw
  have hE' := kI_good hE gc kW_ok
  have gQ := horI_good k hQ hE' hw
  have gD := maI_ok k hD hw gQ g2
  have gm := maI_ok k h1 hw g3 g1
  have gy := sqI_ok k hy hw
  rw [pvR_words] at gP
  simp only [dw, List.map_cons, arV, arL, arD, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero] at *
  set W := val w
  set T0 : Binary64 := ExecFloat.Binary.ofNatBits a0
  set T1 : Binary64 := ExecFloat.Binary.ofNatBits a1
  set T2 : Binary64 := ExecFloat.Binary.ofNatBits a2
  set T3 : Binary64 := ExecFloat.Binary.ofNatBits a3
  have B : ∀ {v : Binary64} {X : ℝ} {a : IV}, a.Good 128 v X → |val v| * 2 ^ 128 ≤ mg a.lo a.hi + a.e := fun {v X a} g => by
    have m := mg_bd g.lo g.hi
    rw [abs_mul, abs_of_pos p] at m
    have := mul_le_mul_of_nonneg_right (abs_add_le (val v - X) X) p.le
    rw [sub_add_cancel, add_mul] at this; linarith only [this, m, g.e]
  simp only [List.all_cons, Bool.and_eq_true] at hm
  have S : ∀ {w : ℕ}, Nat.ble (mg (wz 128 w) (wz 128 w)) (2 ^ 139) = true → decodes w (mkRat (wz 128 w) (2 ^ 128)) = true →
      |val (ExecFloat.Binary.ofNatBits w : Binary64)| ≤ 2 ^ 11 := fun {w} h d => by
    have m := B (wI_good d)
    have h : ((mg (wz 128 w) (wz 128 w) : ℕ) : ℝ) ≤ 2 ^ 139 := by exact_mod_cast Nat.le_of_ble_eq_true h
    refine le_of_mul_le_mul_right (m.trans ?_) p
    rw [wI]; push_cast; linarith only [h]
  have s0 := S hm.1 w0
  have s2 := S hm.2.2.1 w2
  have pp := prd_err b hw.fin g2.fin hw1 s2 (by norm_num) (by norm_num)
  obtain ⟨pr, hpr⟩ : ∃ pr, pr = prdD b w T2 := ⟨_, rfl⟩
  have hp1 : pr.1 = w * T2 := by rw [hpr]; rfl
  rw [← hpr] at pp ⊢
  have p1 : |val pr.1| ≤ 2 ^ 12 := pp.h.trans (by norm_num)
  have vv := two_err g0.fin pp.fh (s0.trans (by norm_num)) (p1.trans (by norm_num)) le_rfl
  have hv1 : val (t2s T0 pr.1).1 = val (T0 + w * T2) := by
    obtain ⟨-, -, v, -⟩ := t2s_spec g0.fin pp.fh (s0.trans (by norm_num)) (p1.trans (by norm_num))
    obtain ⟨-, v', -⟩ := op_add g0.fin pp.fh (((abs_add_le _ _).trans (add_le_add s0 p1)).trans (by norm_num))
    rw [v, ← v', hp1]
  have vs : val (t2s T0 pr.1).1 + val (t2s T0 pr.1).2 = val T0 + val pr.1 := by
    have := vv.e; rw [abs_le] at this; linarith only [this.1, this.2]
  set vt := t2s T0 pr.1
  have eq : |val pr.1 - W * val T2| * 2 ^ 128 ≤ q.e := by rw [hp1]; exact gq.e
  have es : |val vt.1 - (val T0 + W * val T2)| * 2 ^ 128 ≤ s.e := by rw [hv1]; exact gs.e
  have t300 : (1 : ℝ) / 2 ^ 300 * 2 ^ 128 ≤ 1 / 2 ^ 100 := by norm_num
  have q1 : |val pr.2| * 2 ^ 128 ≤ q.e + 1 := by
    have := mul_le_mul_of_nonneg_right (tri2 pp.e (show |-(val pr.1 - W * val T2)| ≤ _ from (abs_neg _).le)) p.le
    rw [show val pr.1 + val pr.2 - W * val T2 + -(val pr.1 - W * val T2) = val pr.2 by ring, add_mul] at this
    linarith only [this, eq, t300, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)]
  have v1 : |val vt.2| * 2 ^ 128 ≤ s.e + q.e := by
    have := mul_le_mul_of_nonneg_right (tri2 (show |-(val vt.1 - (val T0 + W * val T2))| ≤ _ from (abs_neg _).le) (le_refl |val pr.1 - W * val T2|)) p.le
    rw [show -(val vt.1 - (val T0 + W * val T2)) + (val pr.1 - W * val T2) = val vt.2 by linarith only [vs], add_mul] at this
    linarith only [this, eq, es]
  have own : ∀ {v : Binary64} {n : ℕ}, Fin64 v → |val v| * 2 ^ 128 ≤ n → IV.Good 128 ⟨-(n : ℤ), n, 0⟩ v (val v) := fun {v n} f h => by
    have a := abs_mul (val v) (2 ^ 128); rw [abs_of_pos p] at a; rw [← a] at h
    obtain ⟨h0, h1⟩ := abs_le.1 h
    exact ⟨f, by push_cast; exact h0, by push_cast; exact h1, by simp⟩
  have G2 := addI_ok k h2 (own pp.fl (n := q.e + 1) (by push_cast; exact q1)) gm
  have G3 := addI_ok k h3 G2 (own vv.fl (n := s.e + q.e) (by push_cast; exact v1))
  have gL := maI_ok k hl' gy gP G3
  have R0 : rv 2 (a0 :: a1 :: a2 :: a3 :: cs) W = val T0 + val T1 + W * (val T2 + val T3 + W * rv 0 cs W) := rfl
  set PP := rv 0 cs W
  obtain ⟨lo', hlo⟩ : ∃ l' : Binary64, l' = maD b (w * w) (horD b (cs.map dw) w) (pr.2 + maD b w T3 T1 + vt.2) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = val pr.2 + (val T1 + val T3 * W) + val vt.2 + PP * (W * W) := ⟨_, rfl⟩
  rw [← hL] at gL
  change IV.Good 128 l (maD b (w * w) (horD b (cs.map dw) w) (pr.2 + maD b w T3 T1 + vt.2)) L at gL
  rw [← hlo] at gL ⊢
  have dd : |val pr.1 + val pr.2 - W * val T2| * 2 ^ 128 ≤ 1 / 2 ^ 100 := (mul_le_mul_of_nonneg_right pp.e p.le).trans t300
  have two : (1 : ℝ) / 2 ^ 100 ≤ 1 := by norm_num
  refine ⟨vv.fh, ?_, gL.fin, B gL, ?_, ?_, ?_, ?_⟩
  · rw [hv1]; push_cast; exact B gs
  · rw [R0]
    have := mul_le_mul_of_nonneg_right (abs_add_le (val lo' - L) (val pr.1 + val pr.2 - W * val T2)) p.le
    rw [show val lo' - L + (val pr.1 + val pr.2 - W * val T2) = val vt.1 + val lo' - (val T0 + val T1 + W * (val T2 + val T3 + W * PP)) by rw [hL]; linarith only [vs],
      add_mul] at this
    linarith only [this, gL.e, dd, two]
  · rw [R0]
    have a := gL.lo; have c := gs.lo
    have q1' := mul_le_mul_of_nonneg_right (le_abs_self (val pr.2)) p.le
    have v1' := mul_le_mul_of_nonneg_right (le_abs_self (val vt.2)) p.le
    rw [hL] at a
    push_cast; linarith only [a, c, q1, v1, q1', v1']
  · rw [R0]
    have a := gL.hi; have c := gs.hi
    have q1' := mul_le_mul_of_nonneg_right (neg_abs_le (val pr.2)) p.le
    have v1' := mul_le_mul_of_nonneg_right (neg_abs_le (val vt.2)) p.le
    rw [hL] at a
    push_cast; linarith only [a, c, q1, v1, q1', v1']
  · have e3 : rD i W = val T2 + pvR (kR kW (cs.map fun w => val (dw w))) W * W + val T3 := by
      have h2 : val T2 * 2 ^ 128 = (wz 128 a2 : ℤ) := le_antisymm g2.hi g2.lo
      have h3 : val T3 * 2 ^ 128 = (wz 128 a3 : ℤ) := le_antisymm g3.hi g3.lo
      rw [hrD, div_eq_iff p.ne']
      show Mathri.Poly.ev (Mathri.Poly.derivFrom 1 (Int.add (wz 128 a2) (wz 128 a3) :: mrg 0 (cs.map (wz 128)))) W = _
      rw [mrg_zero, Mathri.Poly.derivFrom, Mathri.Poly.ev, kR_ev W kW cs 2 kW_val (by rw [hc]; rfl) wc, Int.add_def]
      push_cast
      rw [← h2, ← h3]; ring
    rw [e3]
    refine ⟨gD.fin, ?_, ?_, ?_⟩
    · have a := gD.lo; have c := g3.lo
      push_cast; linarith only [a, c]
    · have a := gD.hi; have c := g3.hi
      push_cast; linarith only [a, c]
    · have a := gD.e
      have c := mg_bd g3.lo g3.hi
      rw [abs_mul, abs_of_pos p] at c
      set d := val (maD b w (horD b (kM kW (cs.map fun w => ExecFloat.Binary.ofNatBits w)) w) T2)
      set y := val T2 + pvR (kR kW (cs.map fun w => val (dw w))) W * W
      have := mul_le_mul_of_nonneg_right (abs_sub (d - y) (val T3)) p.le
      rw [show d - y - val T3 = d - (y + val T3) by ring, add_mul] at this
      push_cast; linarith only [this, a, c]

/-- The constant `i`, as the program finds it. -/
private def kT (i : ℕ) : ℕ := [0x4000000000000000, 0x4008000000000000, 0x4010000000000000, 0x4014000000000000,
      0x4018000000000000, 0x401c000000000000, 0x4020000000000000, 0x4022000000000000, 0x4024000000000000, 0x4026000000000000, 0x4028000000000000,
      0x402a000000000000].getD i 0

private instance grM : ∀ (l : List Va) (n : ℕ), Grow ((l.zipIdx n).mapM fun p : Va × ℕ => B.mul "" (.c (kT p.2)) p.1)
  | [], _ => by rw [List.zipIdx_nil, List.mapM_nil]; infer_instance
  | a :: l, n => by
    have := grM l (n + 1)
    rw [List.zipIdx_cons, List.mapM_cons]; infer_instance

private theorem mapM_w (v : ℕ → Binary64) : ∀ (l : List Va) (n : ℕ), n + l.length ≤ 12 →
    Wp v ((l.zipIdx n).mapM fun p : Va × ℕ => B.mul "" (.c (kT p.2)) p.1) fun r => r.map (Va.at v) = kM (kW.drop n) (l.map (Va.at v))
  | [], n, _ => by
    rw [List.zipIdx_nil, List.mapM_nil]
    refine .ret ?_
    cases kW.drop n <;> rfl
  | a :: l, n, h => by
    rw [List.length_cons] at h
    have := grM l (n + 1)
    rw [List.zipIdx_cons, List.mapM_cons]
    refine (mul_w _ _ _).bind fun r hr => (mapM_w v l (n + 1) (by omega)).bind fun q hq => .ret ?_
    have hn : n < kW.length := by show n < 12; omega
    have e : dw (kW[n]'hn) = word (kT n) := by
      have : n < 12 := hn
      interval_cases n <;> rfl
    rw [List.drop_eq_getElem_cons hn, List.map_cons, List.map_cons, kM, hr, hq, e]; rfl

/-- `airyK` from the two polynomials' coefficients. -/
private def airyR (b : Bool) (w : Va) (T : List Va) (P : Va) (E : List Va) : B (List Va) := do
  let D ← B.hor b E w
  let p ← B.prd b "p" w (T.getD 2 w)
  let v ← B.two "v" (T.getD 0 w) p.h
  let D ← B.ma b "D" w D (T.getD 2 w)
  let m ← B.add "" (← B.add "" p.l (← B.ma b "" w (T.getD 3 w) (T.getD 1 w))) v.l
  let l ← B.ma b "l" (← B.mul "" w w) P m
  return [v.h, l, D]

private instance (b : Bool) (w : Va) (T : List Va) (P : Va) (E : List Va) : Grow (airyR b w T P E) := by unfold airyR; infer_instance

set_option synthInstance.maxSize 100000 in
theorem airyK_w (b : Bool) (v : ℕ → Binary64) (w : Va) {T : List Va} (hT : T.length = 16) :
    Wp v (airyK b [w] T) fun r => r.map (Va.at v) = [(arV b (T.map (Va.at v)) (w.at v)).1, arL b (T.map (Va.at v)) (w.at v), arD b (T.map (Va.at v)) (w.at v)] := by
  have get : ∀ i < 16, (T.getD i w).at v = (T.map (Va.at v)).getD i (w.at v) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (hT ▸ hi), List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hT ▸ hi), List.getElem_map]
  have e : airyK b [w] T = (B.hor b (T.drop 4) w >>= fun P => ((T.drop 4).zipIdx 0).mapM (fun p : Va × ℕ => B.mul "" (.c (kT p.2)) p.1) >>= fun E => airyR b w T P E) := rfl
  have := grM (T.drop 4) 0
  rw [e]
  refine (hor_w b _ _).bind fun P hP => (mapM_w v (T.drop 4) 0 (by rw [List.length_drop, hT])).bind fun E hE => ?_
  unfold airyR
  refine (hor_w b _ _).bind fun D0 hD0 =>
    (prd_w _ _ _ _).bind fun p hp => (two_w _ _ _).bind fun V hV => (ma_w _ _ _ _ _).bind fun D hD => (ma_w _ _ _ _ _).bind fun m1 h1 =>
    (add_w _ _ _).bind fun m2 h2 => (add_w _ _ _).bind fun m3 h3 => (mul_w _ _ _).bind fun y hy => (ma_w _ _ _ _ _).bind fun l hl => .ret ?_
  have p1 := congrArg Prod.fst hp; have p2 := congrArg Prod.snd hp
  rw [at_fst] at p1
  rw [at_snd] at p2
  have hV : V.at v = arV b (T.map (Va.at v)) (w.at v) := by rw [hV, p1, get 0 (by norm_num), get 2 (by norm_num)]; rfl
  have v1 := congrArg Prod.fst hV; have v2 := congrArg Prod.snd hV
  rw [at_fst] at v1
  rw [at_snd] at v2
  simp only [List.map_cons, List.map_nil]
  rw [v1, hl, hP, hy, h3, h2, h1, v2, p2, hD, hD0, hE, get 1 (by norm_num), get 2 (by norm_num), get 3 (by norm_num), List.map_drop]
  rfl

end Mathri.Special.BesselN.F64
