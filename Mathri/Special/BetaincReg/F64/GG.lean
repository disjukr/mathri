/-
The program's tables of `G(B, n) = 2^(K·(B-c-1/2))·Γ(A+B)/(Γ(A)·Γ(1+B)·l^B)`, `c ≤ B < c + 1`, `n = 1/l²`: checks of polynomials in `s = B - c`
and `n`. A closer polynomial `R` (`Mathri.Special.BetaincReg.F64.GGData`) has the derivatives of `log G` in `n` (`ggN`, by the series of `GamSer`)
and, at `n = 0`, in `B` (`ggU`, by that of `log Γ` at `c + 3/2`), and is near the program's (`ggP`).
-/
module

public import Mathri.Special.BetaincReg.F64.Ln
public import Mathri.Special.BetaincReg.F64.GGData
public import Mathri.Special.BetaincReg.F64.HornerE
public import Mathri.Special.BetaincReg.F64.Tab.GG
public import Mathri.Real.PiBounds
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathri.Special.BetaincReg.UniSpec
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Tab.GG FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open scoped Nat

set_option exponentiation.threshold 2000

/-- `|gsD·∂_n R - (gsD·∂_n(B·S))·R| ≤ gsD·R/2^e`, on `n` and `s`. -/
def ggNBox (R : List (List ℤ)) (c e T : ℕ) (b : Bx) : Bool :=
  forceD (dx b) fun n => forceD (dy b) fun s => forceD (t2 (Alg.du b) n s R) fun r => forceH ((Alg.hp b).add ((Alg.hp b).c c) s.v) fun B =>
    forceH ((Alg.hp b).mul B B) fun w => forceH ((Alg.hp b).mul B (tab (Alg.hp b) n.v (t1 (Alg.hp b) w) gsE)) fun l =>
      forceH ((Alg.hp b).sm (2 ^ e : ℕ) ((Alg.hp b).sub ((Alg.hp b).sm gsD r.d) ((Alg.hp b).mul l r.v))) fun d =>
        hnS b T ((Alg.hp b).add ((Alg.hp b).sm gsD r.v) d) && hnS b T ((Alg.hp b).sub ((Alg.hp b).sm gsD r.v) d) && hnS b T (hadd b r.v (hc (-1)))

/-- The derivative of `x·l(x)`. -/
def dList : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, a :: l => k * a :: dList (k + 1) l

/-- `|R' - (K - D)·R| ≤ R/2^e` at `n = 0`, on `s`, times `2^100·2^j`, `D` of `j + 1` terms in `h = s - 1/2`. -/
def ggUBox (R : List ℤ) (K : ℤ) (L : List ℤ) (e T : ℕ) (b : Bx) : Bool :=
  forceD (dx b) fun s => forceD (t1 (Alg.du b) s R) fun r => forceH ((Alg.hp b).add ((Alg.hp b).sm 2 s.v) ((Alg.hp b).c (-1))) fun h =>
    forceH (tabH (Alg.hp b) h ((Alg.hp b).c 2) (Alg.hp b).c (dList 1 L)) fun d =>
      forceH ((Alg.hp b).sm (2 ^ e : ℕ) ((Alg.hp b).add ((Alg.hp b).sm (2 ^ (L.length - 1) : ℕ)
        ((Alg.hp b).sub ((Alg.hp b).sm (2 ^ 100 : ℕ) r.d) ((Alg.hp b).sm K r.v))) ((Alg.hp b).mul d r.v))) fun q => forceH
          ((Alg.hp b).sm (2 ^ (100 + (L.length - 1)) : ℕ) r.v) fun m =>
          hnS b T ((Alg.hp b).add m q) && hnS b T ((Alg.hp b).sub m q) && hnS b T (hadd b r.v (hc (-1)))

/-- The words of a cell, by powers of `s1` and `s0`. -/
def ggW (c : ℕ) : List (List (BitVec 64)) :=
  let a := (ggA.drop (64 * c)).take 64
  let d := (ggD.drop (16 * c)).take 16
  [a.take 16, (a.drop 16).take 15, (a.drop 31).take 14, (a.drop 45).take 12, a.drop 57 ++ d.take 3, (d.drop 3).take 8, (d.drop 11).take 5]

/-- `2^406` times the program's polynomial, `N/2^46` the scale of `n`. -/
def ggPA {α : Type} (A : Alg α) (W : List (List (BitVec 64))) (E : ℤ) (N : ℤ) (s n : α) : α :=
  A.fo (A.add (A.sm 2 s) (A.c (-1))) fun s0 => A.fo (A.add (A.sm N n) (A.c (-(2 ^ 46 : ℕ)))) fun s1 =>
    A.add (A.c (2 ^ 276 * E)) (tabH A s1 (A.c (2 ^ 46 : ℕ)) (tab A s0 fun w => A.c (iv w)) W)

/-- `|P - R| ≤ R·k/2^60`, on `s` and `n`. -/
def ggPBox (W : List (List (BitVec 64))) (E N : ℤ) (R : List (List ℤ)) (k T : ℕ) (b : Bx) : Bool :=
  forceH (hx b) fun s => forceH (hy b) fun n => forceH ((Alg.hp b).sm (2 ^ 306 : ℕ) (t2 (Alg.hp b) n s R)) fun r =>
    forceH ((Alg.hp b).sm (2 ^ 60 : ℕ) ((Alg.hp b).sub (ggPA (Alg.hp b) W E N s n) r)) fun d => forceH ((Alg.hp b).sm k r) fun r =>
      hnS b T ((Alg.hp b).add r d) && hnS b T ((Alg.hp b).sub r d)

/-- `N`: the scale of `n`, times `2^46`. -/
def ggNZ (c : ℕ) : ℤ := iv (ggN.getD c 0) / 2 ^ 84

/-! ## The cells -/

def ggRs : List (List (List ℤ)) := [ggR0, ggR1, ggR2, ggR3, ggR4, ggR5, ggR6, ggR7]
def ggLs : List (List ℤ) := [ggL0, ggL1, ggL2, ggL3, ggL4, ggL5, ggL6, ggL7]
def ggR (c : ℕ) : List (List ℤ) := ggRs.getD c []
def ggL (c : ℕ) : List ℤ := ggLs.getD c []

/-- `1/n` is above this. -/
def ggM (c : ℕ) : ℕ := ((15 + c) ^ 2 - 1) / 4

def zI : Iv := ⟨0, 0, 1, 0⟩
def ggNOK (c : ℕ) : Bool := ggNBox (ggR c) c 54 1800 ⟨1500, 30, 60, ⟨0, 1, 1, ggM c⟩, ⟨0, 1, 1, 1⟩, zI⟩
def ggUOK (c : ℕ) : Bool := ggUBox ((ggR c).headD []) (ggK.getD c 0) (ggL c) 60 90 ⟨1000, 90, 1, ⟨0, 1, 1, 1⟩, zI, zI⟩
def ggPOK (c : ℕ) : Bool := (List.range 4).all fun i => (List.range 2).all fun j =>
  ggPBox (ggW c) (iv (ggE.getD c 0)) (ggNZ c) (ggR c) 20 288 ⟨1200, 24, 12, ⟨i, i + 1, 4, 4⟩, ⟨j, j + 1, 2 * ggM c, 2 * ggM c⟩, zI⟩

/-- `R·Γ(c + 3/2)` at `s = 1/2`, `n = 0`, over `√π`. -/
def ggAv (c : ℕ) : ℚ :=
  t1 (α := ℚ) ⟨fun z => z, fun z x => z * x, (· + ·), (· * ·), fun a k => k a⟩ (1 / 2 : ℚ) ((ggR c).headD []) /
  2 ^ 100 * (2 * (c + 1) - 1 : ℕ)‼ / 2 ^ (c + 1)
def ggAOK (c : ℕ) : Bool :=
  decide (0 < ggAv c ∧ 1 - 1 / 2 ^ 61 ≤ ggAv c ^ 2 * Mathri.Real.piLo270 ∧ ggAv c ^ 2 * Mathri.Real.piHi270 ≤ 1 + 1 / 2 ^ 61)

theorem ggc_pos (c : ℕ) : (0 : ℚ) < (2 * c + 3 : ℕ) / 2 := by positivity
def ggLOK (c : ℕ) : Bool := decide (lgE ((2 * c + 3 : ℕ) / 2) (ggc_pos c) (ggL c).length (ggL c) ≤ 1 / 2 ^ 61)

/-- The words are what `iv` makes of them. -/
def ggWOK (c : ℕ) : Bool :=
  (ggW c).all (List.all · ivOK) && ivOK (ggE.getD c 0) && ivOK (ggN.getD c 0) && decide (ggNZ c * 2 ^ 84 = iv (ggN.getD c 0)) && decide ((ggW c).length = 7)

/-! ## What the checks prove -/

private theorem abs_of {P p r x : ℝ} (hP : 0 < P) (hp : 0 < p) (h1 : 0 ≤ P * (r + p * x)) (h2 : 0 ≤ P * (r - p * x)) : |x| ≤ 1 / p * r := by
  have a := nonneg_of_mul_nonneg_right h1 hP
  have b := nonneg_of_mul_nonneg_right h2 hP
  rw [one_div_mul_eq_div, le_div_iff₀ hp]
  rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith only [a, b]

theorem ggNBox_spec {R : List (List ℤ)} {c e T : ℕ} {b : Bx} (h : ggNBox R c e T b = true) (hB : 0 < b.B) {n s z : ℝ} (h1 : b.X.In n) (h2 : b.Y.In s)
    (h3 : b.Z.In z) : ∃ r', HasDerivAt (fun n => t2 Alg.re n s R) r' n ∧
      |r' - (c + s) * tab Alg.re n (t1 Alg.re ((c + s) ^ 2)) gsE / gsD * t2 Alg.re n s R| ≤ 1 / 2 ^ e * t2 Alg.re n s R ∧ 1 ≤ t2 Alg.re n s R := by
  have D0 : (0 : ℝ) < gsD := by norm_num [gsD]
  obtain ⟨r', g1, g2, g3⟩ := t2_ok (dx_ok (b := b)) (dy_ok (b := b)) R
  simp only [ggNBox, forceD_eq, forceH_eq, Bool.and_eq_true] at h
  obtain ⟨⟨a1, a2⟩, a3⟩ := h
  have kB := hp_add (hp_c (b := b) c) (hy_ok (b := b))
  have kw := hp_mul kB kB
  have kr : ∀ a : List ℤ, IsH b _ (t1 (Alg.hp b) _ a) := gs_tab_hp kw (r := fun a _ _ _ => Alg.re.c a) hp_c
  have kl := hp_mul kB (gs_tab_hp (hx_ok (b := b)) kr gsE)
  have kd := hp_sm (2 ^ e : ℕ) (hp_add (hp_sm gsD g2) (hp_sm (-1) (hp_mul kl g1)))
  have b1 := hnS_spec (hp_add (hp_sm gsD g1) kd) a1 hB h1 h2 h3
  have b2 := hnS_spec (hp_add (hp_sm gsD g1) (hp_sm (-1) kd)) a2 hB h1 h2 h3
  have b3 := hnS_spec (hadd_ok g1 (hc_ok (-1))) a3 hB h1 h2 h3
  refine ⟨r' n s z, g3 n s z, ?_, by push_cast at b3; linarith only [b3]⟩
  simp only [re_add, re_sm, re_mul, re_c] at b1 b2
  push_cast at b1 b2
  change 0 ≤ (gsD : ℝ) * _ + 2 ^ e * (gsD * _ + -1 * ((c + s) * tab Alg.re n (t1 Alg.re ((c + s) * (c + s))) gsE * _)) at b1
  change 0 ≤ (gsD : ℝ) * _ + -1 * (2 ^ e * (gsD * _ + -1 * ((c + s) * tab Alg.re n (t1 Alg.re ((c + s) * (c + s))) gsE * _))) at b2
  rw [show (c + s) * (c + s) = (c + s) ^ 2 by ring] at b1 b2
  generalize t2 Alg.re n s R = r at *
  generalize tab Alg.re n (t1 Alg.re ((c + s) ^ 2)) gsE = l at *
  generalize r' n s z = d at *
  have p : (0 : ℝ) < 2 ^ e := by positivity
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ (mul_pos D0 p) <;> field_simp <;> linarith only [b1, b2]

theorem dList_len : ∀ (k : ℕ) (l : List ℤ), (dList k l).length = l.length
  | _, [] => rfl
  | k, a :: l => by simp [dList, dList_len (k + 1) l]

theorem ggUBox_spec {R L : List ℤ} {K : ℤ} {e T : ℕ} {b : Bx} (h : ggUBox R K L e T b = true) (hB : 0 < b.B) {s y z : ℝ} (h1 : b.X.In s) (h2 : b.Y.In y)
    (h3 : b.Z.In z) : ∃ r', HasDerivAt (fun s => t1 Alg.re s R) r' s ∧
      |r' - (K / 2 ^ 100 - t1 Alg.re (s - 1 / 2) (dList 1 L) / 2 ^ 100) * t1 Alg.re s R| ≤ 1 / 2 ^ e * t1 Alg.re s R ∧ 1 ≤ t1 Alg.re s R := by
  obtain ⟨r', g1, g2, g3⟩ := t1_ok (dx_ok (b := b)) R
  simp only [ggUBox, forceD_eq, forceH_eq, Bool.and_eq_true] at h
  obtain ⟨⟨a1, a2⟩, a3⟩ := h
  have kh := hp_add (hp_sm 2 (hx_ok (b := b))) (hp_c (-1))
  have kl := gs_tabH_hp kh (hp_c 2) (r := fun a _ _ _ => Alg.re.c a) hp_c (dList 1 L)
  have kd := hp_sm (2 ^ e : ℕ) (hp_add (hp_sm (2 ^ (L.length - 1) : ℕ) (hp_add (hp_sm (2 ^ 100 : ℕ) g2) (hp_sm (-1) (hp_sm K g1)))) (hp_mul kl g1))
  have km := hp_sm (2 ^ (100 + (L.length - 1)) : ℕ) g1
  have b1 := hnS_spec (hp_add km kd) a1 hB h1 h2 h3
  have b2 := hnS_spec (hp_add km (hp_sm (-1) kd)) a2 hB h1 h2 h3
  have b3 := hnS_spec (hadd_ok g1 (hc_ok (-1))) a3 hB h1 h2 h3
  refine ⟨r' s y z, g3 s y z, ?_, by push_cast at b3; linarith only [b3]⟩
  simp only [re_add, re_sm, re_mul, re_c] at b1 b2
  rw [gs_tabH_re _ (by norm_num), dList_len] at b1 b2
  push_cast at b1 b2
  rw [show (2 * s + -1) / 2 = s - 1 / 2 by ring] at b1 b2
  change 0 ≤ (_ : ℝ) + 2 ^ e * (2 ^ (L.length - 1) * _ + 2 ^ (L.length - 1) * t1 Alg.re (s - 1 / 2) (dList 1 L) * _) at b1
  change 0 ≤ (_ : ℝ) + -1 * (2 ^ e * (2 ^ (L.length - 1) * _ + 2 ^ (L.length - 1) * t1 Alg.re (s - 1 / 2) (dList 1 L) * _)) at b2
  generalize t1 Alg.re s R = r at *
  generalize t1 Alg.re (s - 1 / 2) (dList 1 L) = l at *
  generalize r' s y z = d at *
  generalize L.length - 1 = j at *
  have p : (0 : ℝ) < 2 ^ e := by positivity
  have q : (0 : ℝ) < 2 ^ j := by positivity
  rw [pow_add] at b1 b2
  refine abs_of (mul_pos q (by positivity : (0 : ℝ) < 2 ^ 100)) p (b1.trans_eq ?_) (b2.trans_eq ?_) <;> ring

/-- The program's polynomial. -/
noncomputable def ggQ (c : ℕ) (s n : ℝ) : ℝ :=
  val (d64 (ggE.getD c 0).toNat) + hR (val (d64 (ggN.getD c 0).toNat) * n - 1) (hR (2 * s - 1) fun w => val (d64 w.toNat)) (ggW c)

private theorem ggPA_re {c : ℕ} (h : ggWOK c = true) (s n : ℝ) : ggPA Alg.re (ggW c) (iv (ggE.getD c 0)) (ggNZ c) s n = 2 ^ 406 * ggQ c s n := by
  simp only [ggWOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := h
  have i2 := ivOK_spec k2
  have i3 := ivOK_spec k3
  rw [← k4, Int.cast_mul, Int.cast_pow] at i3
  simp only [ggPA, re_fo, re_add, re_sm, re_c]
  rw [gs_tabH_re _ (by norm_num), k5, hR_tab, funext (hR_tab _ _)]
  have e1 : ∀ x : ℝ, ∀ l ∈ ggW c, hR x (fun w => (iv w : ℝ)) l = 2 ^ 130 * hR x (fun w => val (d64 w.toNat)) l := fun x l hl =>
    hR_smul x _ fun w hw => ivOK_spec (k1 l hl w hw)
  rw [hR_smul _ (2 ^ 130) (e1 _), ggQ, Int.cast_mul, i2]
  have e2 : ((ggNZ c : ℝ) * n + ((-((2 ^ 46 : ℕ) : ℤ) : ℤ) : ℝ)) / (((2 ^ 46 : ℕ) : ℤ) : ℝ) = val (d64 (ggN.getD c 0).toNat) * n - 1 := by
    have : (ggNZ c : ℝ) = 2 ^ 46 * val (d64 (ggN.getD c 0).toNat) := by
      refine mul_right_cancel₀ (by norm_num : (2 : ℝ) ^ 84 ≠ 0) ?_
      generalize val (d64 (ggN.getD c 0).toNat) = v at *
      push_cast at i3
      rw [i3]; ring
    rw [this]; push_cast; ring
  have e3 : ((2 : ℤ) : ℝ) * s + ((-1 : ℤ) : ℝ) = 2 * s - 1 := by push_cast; ring
  rw [e2, e3]
  push_cast
  ring

private theorem gs_t2_hp {b : Bx} {x y : ℝ → ℝ → ℝ → ℝ} {X Y : HP} (hX : IsH b x X) (hY : IsH b y Y) (l : List (List ℤ)) :
    IsH b (fun u v s => t2 Alg.re (x u v s) (y u v s) l) (t2 (Alg.hp b) X Y l) :=
  gs_tab_hp hX (r := fun a u v s => t1 Alg.re (y u v s) a) (gs_tab_hp hY (r := fun a _ _ _ => Alg.re.c a) hp_c) l

private theorem ggPA_hp {b : Bx} {x y : ℝ → ℝ → ℝ → ℝ} {X Y : HP} (W : List (List (BitVec 64))) (E N : ℤ) (hX : IsH b x X) (hY : IsH b y Y) :
    IsH b (fun u v s => ggPA Alg.re W E N (x u v s) (y u v s)) (ggPA (Alg.hp b) W E N X Y) := by
  simp only [ggPA, hp_fo, re_fo]
  have k0 := hp_add (hp_sm 2 hX) (hp_c (-1))
  exact hp_add (hp_c _) (gs_tabH_hp (hp_add (hp_sm N hY) (hp_c _)) (hp_c _)
    (gs_tab_hp k0 (r := fun w _ _ _ => Alg.re.c (iv w)) fun w => hp_c (iv w)) W)

theorem ggPBox_spec {c k T : ℕ} {b : Bx} (hw : ggWOK c = true) (h : ggPBox (ggW c) (iv (ggE.getD c 0)) (ggNZ c) (ggR c) k T b = true) (hB : 0 < b.B)
    {s n z : ℝ} (h1 : b.X.In s) (h2 : b.Y.In n) (h3 : b.Z.In z) :
    |ggQ c s n - t2 Alg.re n s (ggR c) / 2 ^ 100| ≤ k / 2 ^ 60 * (t2 Alg.re n s (ggR c) / 2 ^ 100) := by
  simp only [ggPBox, forceH_eq, Bool.and_eq_true] at h
  obtain ⟨a1, a2⟩ := h
  have kr := hp_sm (2 ^ 306 : ℕ) (gs_t2_hp (hy_ok (b := b)) (hx_ok (b := b)) (ggR c))
  have kp := ggPA_hp (ggW c) (iv (ggE.getD c 0)) (ggNZ c) (hx_ok (b := b)) (hy_ok (b := b))
  have kd := hp_sm (2 ^ 60 : ℕ) (hp_add kp (hp_sm (-1) kr))
  have b1 := hnS_spec (hp_add (hp_sm k kr) kd) a1 hB h1 h2 h3
  have b2 := hnS_spec (hp_add (hp_sm k kr) (hp_sm (-1) kd)) a2 hB h1 h2 h3
  simp only [re_add, re_sm, ggPA_re hw] at b1 b2
  push_cast at b1 b2
  generalize t2 Alg.re n s (ggR c) = r at *
  generalize ggQ c s n = q at *
  have := abs_of (P := 2 ^ 406) (p := 2 ^ 60) (r := k * (r / 2 ^ 100)) (x := q - r / 2 ^ 100) (by positivity) (by positivity)
    (b1.trans_eq (by ring)) (b2.trans_eq (by ring))
  exact this.trans_eq (by ring)

/-- The checks of a cell but `ggNOK`. -/
def ggOK (c : ℕ) : Bool := ggWOK c && ggAOK c && ggLOK c && ggUOK c && ggPOK c

end Mathri.Special.BetaincReg.F64
