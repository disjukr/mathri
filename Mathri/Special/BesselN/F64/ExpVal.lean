/-
The value of the program below the transition (`expoV`), and its steps up to the exponent (`geo_ok`): `r`, `u`, `w`, `g`, `X` and `η`.
-/
module

public import Mathri.Special.BesselN.F64.ExpGeo
public import Mathri.Special.BesselN.F64.ExpEta
public import Mathri.Special.BesselN.F64.ExpRed
public import Mathri.Special.BesselN.F64.ExpSum
public import Mathri.Special.BesselN.F64.ExpPick
public import Mathri.Special.BesselN.F64.ExpReal
public import Mathri.Special.BesselN.F64.SmallScale
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Log2 Mathri.Special.F64 Mathri.F64 FloatLib.Floats Mathri.Special.BesselN.F64.ExpFit
open Mathri.IR.SL (word)
open Border (Ph)

/-- `x`, at least `2^-75`. -/
def x1V (x : Binary64) : Binary64 := if x < word 0x3b40000000000000 then word 0x3b40000000000000 else x

/-- What `geoK` gives. -/
structure GeoV where
  r : Binary64 × Binary64
  u : Binary64
  w : Binary64
  g : Binary64
  X : Binary64 × Binary64

def geoV (b : Bool) (n x : Binary64) : GeoV :=
  let r := xrV b n x
  let u := xuV r.1
  ⟨r, u, xwV n r.1, xgV n u, xxV b n x r⟩

/-- `η`. -/
def etaV (b : Bool) (W : L64Words) (n x : Binary64) : Binary64 × Binary64 :=
  let G := geoV b n x
  etV b n G.r G.X (lnPair b W G.X.1)

/-- `±η`, `η` at most 1000. -/
def ecV (y : Bool) (e : Binary64 × Binary64) : Binary64 × Binary64 :=
  let h := if word 0x408f400000000000 < e.1 then word 0x408f400000000000 else e.1
  let l := if word 0x408f400000000000 < e.1 then word 0 else e.2
  (if y then h else -h, if y then l else -l)

/-- The word `k`. -/
def kbV (e : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (kwV e))

/-- The sum, `i` the entry of the table. -/
def suV (b y : Bool) (G : GeoV) (e : Binary64 × Binary64) : Binary64 × Binary64 :=
  let i := (kbV e.1).toNat % 64
  seV b (dlV b e.1 e.2) (amV y G.u) (serV b y (cellN G.g G.u) G.g G.w) (thV i) (tlV i)

/-- **The value of `expB`.** -/
def expoV (b y : Bool) (W : L64Words) (n x : Binary64) : Binary64 :=
  let G := geoV b n (x1V x)
  let e := ecV y (etaV b W n (x1V x))
  let s := suV b y G e
  sc2V (((kbV e.1 + 128000#64) >>> 6) &&& 0xfff#64) (s.1 + s.2)

private theorem c75 : Fin64 (word 0x3b40000000000000) ∧ val (word 0x3b40000000000000) = 1 / 2 ^ 75 := by
  have k := of_decodes (w := 0x3b40000000000000) (q := 1 / 2 ^ 75) (by decide +kernel)
  exact ⟨k.1, k.2.trans (by norm_num)⟩
private theorem c1000 : Fin64 (word 0x408f400000000000) ∧ val (word 0x408f400000000000) = 1000 := by
  have k := of_decodes (w := 0x408f400000000000) (q := 1000) (by decide +kernel)
  exact ⟨k.1, k.2.trans (by norm_num)⟩
private theorem c0 : Fin64 (word 0) ∧ val (word 0) = 0 := by
  have k := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨k.1, k.2.trans (by norm_num)⟩

theorem x1_ok {x : Binary64} (fx : Fin64 x) : Fin64 (x1V x) ∧ 1 / 2 ^ 75 ≤ val (x1V x) ∧ (x1V x = x ∨ val x ≤ 1 / 2 ^ 75 ∧ val (x1V x) = 1 / 2 ^ 75) := by
  obtain ⟨f, v⟩ := c75
  have l := lt_iff fx f
  rw [v] at l
  unfold x1V
  by_cases c : x < word 0x3b40000000000000
  · rw [ite_eq_left c]; exact ⟨f, v.ge, .inr ⟨(l.1 c).le, v⟩⟩
  · rw [ite_eq_right c]; exact ⟨fx, not_lt.1 fun h => c (l.2 h), .inl rfl⟩

/-- The geometry and the exponent. -/
theorem geo_ok (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {n : ℕ} (hn : 16 ≤ n) (n1 : n ≤ 2 ^ 31)
    {m x : Binary64} (fm : Fin64 m) (vm : val m = n) (fx : Fin64 x) (x0 : 1 / 2 ^ 75 ≤ val x) (R : Rg n (val x)) :
    let G := geoV b m x
    let e := etaV b W m x
    Rl G.u (1 / rE n (val x)) (201 / 100) ∧ Rl G.w (wE n (val x)) (502 / 100) ∧ Rl G.g (gE n (val x)) (1005 / 100) ∧ Fin64 e.1 ∧ Fin64 e.2 ∧
      |val e.2| ≤ 2 / 2 ^ 53 * (etaE n (val x) + rE n (val x)) ∧ |val e.1 + val e.2 - etaE n (val x)| ≤ 403 / 100000 / 2 ^ 53 * (etaE n (val x) + rE n (val x)) := by
  intro G e
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have nr : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have nr1 : (n : ℝ) ≤ 2 ^ 31 := by exact_mod_cast n1
  have m1 : 1 ≤ val m := by rw [vm]; linarith only [nr]
  have m2 : val m ≤ 2 ^ 31 := by rw [vm]; exact nr1
  have r0 : 1 ≤ rE n (val x) := by linarith only [R.r0]
  have r1 : rE n (val x) ≤ 2 ^ 31 := R.rn.trans nr1
  have hr := xr_ok b fm fx xp m2 m1 r0 (by rw [vm]; exact R.rs)
  have hd := xr_hd hr r0
  have hu := xu_ok hd r0 r1
  have hw := xw_ok fm m1 m2 hd r0 r1
  have hg := xg_ok fm m1 m2 hu r0 r1
  have hX := xx_ok b fm fx x0 m2 (by rw [vm]; exact R.xn.le) m1 r0 (by rw [vm]; exact R.rn) hr
  rw [vm] at hw hg hX
  have X2 : (n + rE n (val x)) / val x ≤ 2 ^ 107 := by
    rw [div_le_iff₀ xp]
    have := le_trans (by norm_num : (2 : ℝ) ^ 32 ≤ 2 ^ 107 * (1 / 2 ^ 75)) (mul_le_mul_of_nonneg_left x0 (by norm_num))
    linarith only [this, nr1, r1]
  have E := et_ok b hI fm m1 m2 (by linarith only [r0]) hr R.X1 X2 hX (P := etaE n (val x) + rE n (val x)) (by rw [vm]; exact R.pe.symm) (by linarith only [R.η0, r0])
    (by rw [vm]; exact R.np) (by linarith only [R.η0])
  rw [add_sub_cancel_right] at E
  exact ⟨hu, by rw [wE_eq xp R.xn]; exact hw, hg, E.1, E.2.1, E.2.2.1, E.2.2.2⟩

/-- `±η` below the cap. -/
theorem cap_near (y : Bool) {e : Binary64 × Binary64} (f1 : Fin64 e.1) (f2 : Fin64 e.2) (h : val e.1 ≤ 1000) :
    Fin64 (ecV y e).1 ∧ Fin64 (ecV y e).2 ∧ val (ecV y e).1 = (if y then 1 else -1) * val e.1 ∧ val (ecV y e).2 = (if y then 1 else -1) * val e.2 := by
  have c : ¬ word 0x408f400000000000 < e.1 := by rw [lt_iff c1000.1 f1, c1000.2]; exact not_lt.2 h
  unfold ecV
  rw [ite_eq_right c, ite_eq_right c]
  cases y
  · simp only [Bool.false_eq_true, ite_false, neg_one_mul]; exact ⟨neg_fin f1, neg_fin f2, val_neg f1, val_neg f2⟩
  · simp only [ite_true, one_mul]; exact ⟨f1, f2, trivial, trivial⟩

/-- Far: between `L` and 1000. -/
theorem cap_far (y : Bool) {e : Binary64 × Binary64} (f1 : Fin64 e.1) (f2 : Fin64 e.2) {L t : ℝ} (hL : L ≤ 1000) (h : L ≤ val e.1) (t0 : 0 ≤ t) (ht : val e.1 ≤ 1000 → |val e.2| ≤ t) :
    Fin64 (ecV y e).1 ∧ Fin64 (ecV y e).2 ∧ (∃ E, L ≤ E ∧ E ≤ 1000 ∧ val (ecV y e).1 = (if y then 1 else -1) * E) ∧ |val (ecV y e).2| ≤ t := by
  by_cases c : word 0x408f400000000000 < e.1
  · unfold ecV
    rw [ite_eq_left c, ite_eq_left c]
    obtain ⟨g1, v1⟩ := c1000
    obtain ⟨g0, v0⟩ := c0
    cases y
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨neg_fin g1, neg_fin g0, ⟨1000, hL, le_rfl, by rw [val_neg g1, v1, neg_one_mul]⟩, by rw [val_neg g0, v0, neg_zero, abs_zero]; exact t0⟩
    · simp only [ite_true]
      exact ⟨g1, g0, ⟨1000, hL, le_rfl, by rw [v1, one_mul]⟩, by rw [v0, abs_zero]; exact t0⟩
  · have c' : val e.1 ≤ 1000 := by rw [lt_iff c1000.1 f1, c1000.2] at c; exact not_lt.1 c
    obtain ⟨a, b, v, w⟩ := cap_near y f1 f2 c'
    refine ⟨a, b, ⟨_, h, c', v⟩, ?_⟩
    rw [w, abs_mul]; cases y <;> simpa using ht c'

/-- The words of `k`: the exponent `2000 + ⌊k/64⌋` and the entry `k mod 64`. -/
theorem kb_ok {e : Binary64} {k : ℤ} (h : (ExecFloat.Binary.toNatBits (kwV e) : ℤ) % 2 ^ 52 = 2 ^ 51 + k) (hk : |k| ≤ 92334) :
    ((((kbV e + 128000#64) >>> 6) &&& 0xfff#64).toNat : ℤ) = k / 64 + 2000 ∧ (((kbV e).toNat % 64 : ℕ) : ℤ) = k % 64 := by
  have hk := abs_le.1 hk
  have l : ExecFloat.Binary.toNatBits (kwV e) < 2 ^ 64 := toNatBits_lt64 _
  unfold kbV
  generalize ExecFloat.Binary.toNatBits (kwV e) = N at *
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, show (0xfff#64).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, show (128000#64).toNat = 128000 from rfl]
  omega

end Mathri.Special.BesselN.F64
