/-
`s = x² - n²` and the cell of `Z = s/(x² + n²)` (`sqK`): the pair of `s` is within `2^-97` relatively (`sq_ok`), and the place `z` in the cell `i`, whose number is in the low
bits of the third result, within `zW i` units of `2^-53` of `zR i Z` (`cell_ok`).
-/
module

public import Mathri.Special.BesselN.F64.PairRel
public import Mathri.Special.BesselN.F64.PairDiv
public import Mathri.Special.BesselN.F64.TurnFn
public import Mathri.Special.BesselN.F32.TrnEval
import Mathri.Special.BesselN.F64.LomErr
import Mathri.Special.BesselN.F64.HorErr
import Mathri.F64.Quick
import Mathri.F64.FastSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.SL (word)
open Mathri.Special.F64 (pmul)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- `x² - n²`. -/
def sqS (b : Bool) (n x : Binary64) : Binary64 × Binary64 := nrmD (pmul b (t2s x (-n)) (t2s x n))

/-- `(x² - n²)/(x² + n²)`. -/
def sqZ (b : Bool) (n : Binary64) (s : Binary64 × Binary64) : Binary64 × Binary64 :=
  let m := prdD b n n
  let q := t2s (word 0x4000000000000000 * m.1) s.1
  divdD b s (nrmD (q.1, q.2 + maD b (word 0x4000000000000000) m.2 s.2))

/-- The cell, in the low bits. -/
def sqC (b : Bool) (Z : Binary64 × Binary64) : Binary64 :=
  maD b (Z.1 - word 0xbfe3600000000000) (word 0x401ca4b3055ee191) (word 0xbfe0000000000000) + word 0x4338000000000000

/-- The place in the cell. -/
def sqP (b : Bool) (Z : Binary64 × Binary64) : Binary64 :=
  (Z.1 - maD b (sqC b Z - word 0x4338000000000000) (word 0x3fc1e00000000000) (word 0xbfe1240000000000) + Z.2) * word 0x402ca4b3055ee191

private theorem sqD_w (b : Bool) (v : ℕ → Binary64) (n x : ℕ) : Wp v (sqD b (.v n) (.v x)) fun s => s.at v = sqS b (v n) (v x) := by
  unfold sqD
  refine (two_w _ _ _).bind fun d hd => (two_w _ _ _).bind fun a ha => (mdd_w _ _ _ _).bind fun p hp => (nrm_w _ _).mono fun s hs => ?_
  rw [hs, hp, hd, ha]; rfl

instance (b : Bool) (n x : Va) : Grow (sqD b n x) := by unfold sqD; infer_instance

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem sqK_w (b : Bool) (v : ℕ → Binary64) (n x : ℕ) :
    Wp v (sqK b [.v n, .v x]) fun r => r.map (Va.at v) = [(sqS b (v n) (v x)).1, (sqS b (v n) (v x)).2, sqP b (sqZ b (v n) (sqS b (v n) (v x))),
      sqC b (sqZ b (v n) (sqS b (v n) (v x)))] := by
  unfold sqK
  refine (sqD_w b v n x).bind fun s hs => (prd_w _ _ _ _).bind fun m hm => (mul_w _ _ _).bind fun m2 hm2 => (two_w _ _ _).bind fun q hq =>
    (ma_w _ _ _ _ _).bind fun l hl => (add_w _ _ _).bind fun l' hl' => (nrm_w _ _).bind fun e he => (divd_w _ _ _ _).bind fun Z hZ =>
    (sub_w _ _ _).bind fun a ha => (ma_w _ _ _ _ _).bind fun w hw => (add_w _ _ _).bind fun c hc => (sub_w _ _ _).bind fun k hk =>
    (ma_w _ _ _ _ _).bind fun o ho => (sub_w _ _ _).bind fun d hd => (add_w _ _ _).bind fun f hf => (mul_w _ _ _).bind fun z hz => .ret ?_
  have m1 := congrArg Prod.fst hm; have m2' := congrArg Prod.snd hm
  have s1 := congrArg Prod.fst hs; have s2 := congrArg Prod.snd hs
  have q1 := congrArg Prod.fst hq; have q2 := congrArg Prod.snd hq
  rw [at_fst] at m1 s1 q1
  rw [at_snd] at m2' s2 q2
  have E : Z.at v = sqZ b (v n) (sqS b (v n) (v x)) := by
    rw [hZ, he, at_mk, at_mk, hl', hl, m2', s2, q1, q2, hm2, m1, s1]; rfl
  have z1 := congrArg Prod.fst E; have z2 := congrArg Prod.snd E
  rw [at_fst] at z1
  rw [at_snd] at z2
  have C : c.at v = sqC b (sqZ b (v n) (sqS b (v n) (v x))) := by rw [hc, hw, ha, z1]; rfl
  have P : z.at v = sqP b (sqZ b (v n) (sqS b (v n) (v x))) := by rw [hz, hf, hd, ho, hk, C, z1, z2]; rfl
  simp only [List.map_cons, List.map_nil, s1, s2, C, P]

/-- The place in the cell `i`. -/
noncomputable def zR (i : ℕ) (Z : ℝ) : ℝ := (Z - (286 * i - 1097) / 2048) * (8062388144103825 / 2 ^ 49)

variable {n x : Binary64}

theorem sq_ok (b : Bool) (fn : Fin64 n) (fx : Fin64 x) (n0 : 16 ≤ val n) (n1 : val n ≤ 2 ^ 31) (x0 : 0 < val x) (x1 : val x ≤ 2 ^ 32) :
    Rb (sqS b n x) (val x ^ 2 - val n ^ 2) (1 / 2 ^ 97) (1 / 2 ^ 210) := by
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 900 := by norm_num
  have an : |val n| ≤ 2 ^ 31 := by rw [abs_of_pos (by linarith only [n0])]; exact n1
  have ax : |val x| ≤ 2 ^ 32 := by rw [abs_of_pos x0]; exact x1
  have t : ∀ {X : ℝ}, X + X / 2 ^ 53 + 1 / 2 ^ 1000 ≤ X * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 280 ∨ X < 0 := fun {X} => by
    rcases lt_or_ge X 0 with h | h
    · exact .inr h
    · left; have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 280 := by norm_num
      linarith only [h, this]
  have R : ∀ {y : Binary64}, Fin64 y → |val y| ≤ 2 ^ 32 → Rb (t2s x y) (val x + val y) 0 (1 / 2 ^ 280) := fun {y} fy hy => by
    have e := two_err fx fy (ax.trans (le_trans (by norm_num) big)) (hy.trans (le_trans (by norm_num) big)) le_rfl
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 280 := by norm_num
    have h := abs_nonneg (val x + val y)
    exact e.mono (by linarith only [h, this]) (by linarith only [h, this]) (by positivity)
  have r1 := R (y := -n) (neg_fin fn) (by rw [val_neg fn, abs_neg]; exact an.trans (by norm_num))
  have r2 := R fn (an.trans (by norm_num))
  rw [val_neg fn] at r1
  have h := r1.mul (M := 2 ^ 33) (M' := 2 ^ 33) b r2 (((abs_add_le _ _).trans (add_le_add ax ((abs_neg (val n)).le.trans an))).trans (by norm_num)) (((abs_add_le _ _).trans (add_le_add ax an)).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl (by positivity) (by positivity) le_rfl le_rfl (by norm_num) (by norm_num)
  rw [show (val x + -val n) * (val x + val n) = val x ^ 2 - val n ^ 2 by ring] at h
  exact h.mono (by norm_num) (by norm_num)

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (word w) ∧ val (word w) = q := of_decodes h

/-- One rounding, from a bound of the exact value. -/
private theorem r1 {r z M : ℝ} (h : |r - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000) (hz : |z| ≤ M) : |r - z| ≤ M / 2 ^ 53 + 1 / 2 ^ 1000 := by linarith only [h, hz]

private theorem big_le {a : ℝ} (h : a ≤ 2 ^ 100) : a ≤ 2 ^ 900 ∧ a ≤ 2 ^ 1000 := ⟨h.trans (by norm_num), h.trans (by norm_num)⟩

/-- The quotient. -/
theorem sqZ_ok (b : Bool) (fn : Fin64 n) (n0 : 16 ≤ val n) (n1 : val n ≤ 2 ^ 31) {s : Binary64 × Binary64} {S Q : ℝ} (hs : Rb s S (1 / 2 ^ 97) (1 / 2 ^ 210))
    (hQ : Q = 2 * val n ^ 2 + S) (Q1 : Q ≤ 3 * 2 ^ 62) (hS : |S| ≤ 61 / 100 * Q) (Q0 : val n ^ 2 ≤ Q) :
    Pb (sqZ b n s) (S / Q) 2 (1 / 2 ^ 48) (1 / 2 ^ 92) := by
  have n0' : 0 < val n := by linarith only [n0]
  have N0 : 256 ≤ val n ^ 2 := by have := pow_le_pow_left₀ (by norm_num) n0 2; norm_num at this; exact this
  have N1 : val n ^ 2 ≤ 2 ^ 62 := by have := pow_le_pow_left₀ n0'.le n1 2; norm_num at this ⊢; exact this
  have an := (abs_of_pos n0').le
  have z1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 210 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 200 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨z1, z2, z3, z4, z5⟩ := z1
  have m := prd_err b fn fn an an (n1.trans (by norm_num)) (n1.trans (by norm_num))
  rw [show val n * val n = val n ^ 2 by ring] at m
  obtain ⟨f2, v2⟩ : Fin64 (word 0x4000000000000000) ∧ val (word 0x4000000000000000) = 2 := by
    obtain ⟨f, v⟩ := cst (w := 0x4000000000000000) (q := 2) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  unfold sqZ
  dsimp only
  set p := prdD b n n
  have h1 := hs.h; have h2 := hs.l; have h3 := hs.e; have m1 := m.h; have m2 := m.l; have m3 := m.e
  set a := |S| with ha
  have a0 : 0 ≤ a := abs_nonneg S
  have M1 : |2 * val p.1| ≤ 2 ^ 65 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [m1, N1, z1]
  obtain ⟨fd, vd, -⟩ := op_mul f2 m.fh (by rw [v2]; exact (big_le (M1.trans (by norm_num))).2)
  rw [v2, roundAt_of_onGrid (onGrid_two_mul (onGrid_val m.fh))] at vd
  set d := word 0x4000000000000000 * p.1
  -- the head
  have HQ : |val d + val s.1| ≤ Q * (1 + 1 / 2 ^ 48) := by
    have := tri3 (tri2 h3 (show |2 * (val p.1 + val p.2 - val n ^ 2)| ≤ 2 * (1 / 2 ^ 300) by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [m3]))
      (show |-(2 * val p.2)| ≤ 2 * (val n * val n / 2 ^ 53 + 1 / 2 ^ 299) by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [m2])
      (tri2 (ng h2) (le_of_eq (abs_of_pos (show 0 < Q by linarith only [Q0, N0]))))
    rw [show val s.1 + val s.2 - S + 2 * (val p.1 + val p.2 - val n ^ 2) + -(2 * val p.2) + (-val s.2 + Q) = val d + val s.1 by rw [vd, hQ]; ring] at this
    linarith only [this, hS, Q0, N0, z1, z2, z3, z4]
  have fs := hs.fh
  have q := two_err fd hs.fh (by rw [vd]; exact (big_le (M1.trans (by norm_num))).1) (big_le (h1.trans (by linarith only [hS, Q1, z4]))).1 HQ
  set q0 := t2s d s.1
  have q2 := q.l; have q3 := q.e
  -- the low word
  have P2 : |val (word 0x4000000000000000) * val p.2| ≤ 2 * (val n ^ 2 / 2 ^ 53 + 1 / 2 ^ 299) := by
    rw [v2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [m2]
  obtain ⟨fl, r, e1, e2⟩ := maD_ok b f2 m.fl hs.fl P2 h2 (big_le (by linarith only [N1, z2])).1 (big_le (by linarith only [hS, Q1, z4])).1
  set l1 := maD b (word 0x4000000000000000) p.2 s.2
  rw [v2] at e1
  rw [v2] at P2
  have e1' := r1 e1 P2
  have k1 := tri2 e1' P2
  rw [sub_add_cancel] at k1
  have k2 := tri2 k1 h2
  have e2' := r1 e2 k2
  have k3 := tri2 e2' k2
  rw [sub_add_cancel] at k3
  have k4 := tri2 q2 k3
  obtain ⟨fl2, -, e3⟩ := op_add q.fl fl (big_le (k4.trans (by linarith only [hS, Q1, N1, z1, z2, z4]))).2
  have e3' := r1 e3 k4
  have k5 := tri2 e3' k4
  rw [sub_add_cancel] at k5
  have QQ : 256 ≤ Q := by linarith only [Q0, N0]
  have w : Pb (q0.1, q0.2 + l1) Q (Q * (1 + 1 / 2 ^ 47)) (Q * 7 / 2 ^ 53) (Q / 2 ^ 97) := by
    refine ⟨q.fh, fl2, q.h.trans (by linarith only [QQ, z1]), k5.trans (by linarith only [QQ, hS, Q0, z1, z2, z4]), ?_⟩
    have := tri3 (tri3 e3' e2' e1') (tri2 q3 h3) (show |2 * (val p.1 + val p.2 - val n ^ 2)| ≤ 2 * (1 / 2 ^ 300) by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [m3])
    rw [show val (q0.2 + l1) - (val q0.2 + val l1) + (val l1 - (r + val s.2)) + (r - 2 * val p.2) + (val q0.1 + val q0.2 - (val d + val s.1) + (val s.1 + val s.2 - S)) +
      2 * (val p.1 + val p.2 - val n ^ 2) = val q0.1 + val (q0.2 + l1) - Q by rw [vd, hQ]; ring] at this
    exact this.trans (by linarith only [QQ, hS, Q0, z1, z2, z3, z4])
  have aQ : |Q| = Q := abs_of_pos (by linarith only [QQ])
  have w' := w.nrm (S := Q * (1 + 1 / 2 ^ 47)) (big_le (by linarith only [Q1])).1 (big_le (by linarith only [Q1])).1 (by rw [aQ]; linarith only [QQ])
  have z6 : (1 : ℝ) / 2 ^ 991 ≤ 1 / 2 ^ 200 := by norm_num
  have w2 := w'.mono (H' := Q * (101 / 100)) (L' := 1 / 2 ^ 50 * (Q / 2)) (e' := 1 / 2 ^ 95 * (Q / 2)) (by linarith only [QQ, z1]) (by linarith only [QQ, z5]) (by linarith only [QQ, z6])
  set qq := nrmD (q0.1, q0.2 + l1)
  have lowq : Q / 2 ≤ |val qq.1| := by
    have a1 := abs_sub_abs_le_abs_sub Q (Q - val qq.1)
    rw [sub_sub_cancel, aQ] at a1
    have a2 := tri2 (ng w2.e) w2.l
    rw [show -(val qq.1 + val qq.2 - Q) + val qq.2 = Q - val qq.1 by ring] at a2
    linarith only [a1, a2, QQ]
  have s2' : Pb s S (5 / 4 * (Q / 2)) (1 / 2 ^ 50 * (Q / 2)) (1 / 2 ^ 95 * (Q / 2)) :=
    Pb.mono hs (by linarith only [hS, QQ, z4]) (by linarith only [hS, QQ, z4]) (by linarith only [hS, QQ, z4])
  have dv := s2'.divd b w2 lowq (by linarith only [QQ])
    (le_trans (by linarith only [Q1] : _ ≤ (2 : ℝ) ^ 100) (by norm_num)) (le_trans (by linarith only [Q1] : _ ≤ (2 : ℝ) ^ 100) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (.inl ⟨by norm_num, by linarith only [Q1]⟩)
  exact dv.mono (by norm_num) (by norm_num) (by norm_num)

/-- **The cell and the place in it.** -/
private theorem half {z M : ℝ} (h : |z| ≤ M) (hM : M ≤ 1 / 8 - 1 / 2 ^ 20) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 57 + 1 / 2 ^ 80 := by
  have := rdI_ok (K := 100) (M := 2 ^ 97 - 1) (by norm_num) (z := z) (by
    have := mul_le_mul_of_nonneg_right (h.trans hM) (by positivity : (0 : ℝ) ≤ 2 ^ 100)
    refine this.trans ?_
    norm_num)
  rw [show rdI (2 ^ 97 - 1) = 2 ^ 43 + 1 by decide +kernel] at this
  refine le_of_mul_le_mul_right (this.trans ?_) (by positivity : (0 : ℝ) < 2 ^ 100)
  norm_num

/-- A difference with a coarse number near is exact. -/
private theorem sub_grid {x y : ℝ} (h : OnGrid x) {j : ℤ} (hy : y = j / 2048) (h0 : 1 / 2 ^ 4 ≤ |x|) (h1 : |x - y| < 1 / 8) : Model.roundAt fmt (x - y) = x - y := by
  obtain ⟨m, hm⟩ := exists_int_of_le h (-4) (le_trans (by norm_num [zpow_neg]) h0)
  have e : x - y = ((m - j * 2 ^ 45 : ℤ) : ℝ) * 2 ^ (-56 : ℤ) := by
    rw [hm, hy]; push_cast; norm_num [zpow_neg]; ring
  refine roundAt_of_onGrid ?_
  rw [e] at h1 ⊢
  refine onGrid_of_int _ _ ?_ (by norm_num)
  have : |((m - j * 2 ^ 45 : ℤ) : ℝ)| < 2 ^ 53 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-56 : ℤ))] at h1
    norm_num [zpow_neg] at h1 ⊢; linarith only [h1]
  exact_mod_cast this

theorem cell_ok (b : Bool) {p : Binary64 × Binary64} {Z : ℝ} (hp : Pb p Z 2 (1 / 2 ^ 48) (1 / 2 ^ 92)) (h0 : -(6054 / 10000) ≤ Z) (h1 : Z ≤ 5062 / 10000) :
    ∃ i < 8, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sqC b p))).setWidth 32 = BitVec.ofNat 32 i ∧ |zR i Z| ≤ 1 + 1 / 2 ^ 40 ∧ Fin64 (sqP b p) ∧
      |val (sqP b p) - zR i Z| ≤ zW i / 2 ^ 53 := by
  have s0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have big : (100 : ℝ) ≤ 2 ^ 900 ∧ (100 : ℝ) ≤ 2 ^ 1000 := by constructor <;> norm_num
  obtain ⟨big, big'⟩ := big
  obtain ⟨fa, va⟩ : Fin64 (word 0xbfe3600000000000) ∧ val (word 0xbfe3600000000000) = -(155 / 256) := by
    obtain ⟨f, v⟩ := cst (w := 0xbfe3600000000000) (q := -(155 / 256)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fc, vc⟩ : Fin64 (word 0x401ca4b3055ee191) ∧ val (word 0x401ca4b3055ee191) = 8062388144103825 / 2 ^ 50 := by
    obtain ⟨f, v⟩ := cst (w := 0x401ca4b3055ee191) (q := 8062388144103825 / 2 ^ 50) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fh, vh⟩ : Fin64 (word 0xbfe0000000000000) ∧ val (word 0xbfe0000000000000) = -(1 / 2) := by
    obtain ⟨f, v⟩ := cst (w := 0xbfe0000000000000) (q := -(1 / 2)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fs, vs⟩ : Fin64 (word 0x3fc1e00000000000) ∧ val (word 0x3fc1e00000000000) = 286 / 2048 := by
    obtain ⟨f, v⟩ := cst (w := 0x3fc1e00000000000) (q := 286 / 2048) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fb, vb⟩ : Fin64 (word 0xbfe1240000000000) ∧ val (word 0xbfe1240000000000) = -(1097 / 2048) := by
    obtain ⟨f, v⟩ := cst (w := 0xbfe1240000000000) (q := -(1097 / 2048)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fd, vd⟩ : Fin64 (word 0x402ca4b3055ee191) ∧ val (word 0x402ca4b3055ee191) = 8062388144103825 / 2 ^ 49 := by
    obtain ⟨f, v⟩ := cst (w := 0x402ca4b3055ee191) (q := 8062388144103825 / 2 ^ 49) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have aZ : |Z| ≤ 62 / 100 := by rw [abs_le]; constructor <;> linarith only [h0, h1]
  -- the head of `Z`
  have hZ : |val p.1 - Z| ≤ 1 / 2 ^ 47 := by
    have := tri2 hp.e (ng hp.l)
    rw [show val p.1 + val p.2 - Z + -val p.2 = val p.1 - Z by ring] at this
    exact this.trans (by norm_num)
  have Zh : |val p.1| ≤ 63 / 100 := by
    have := tri2 hZ aZ; rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  have k1 : |val p.1 - val (word 0xbfe3600000000000)| ≤ 13 / 10 := by
    have := tri2 Zh (show |(155 / 256 : ℝ)| ≤ 62 / 100 by norm_num [abs_of_pos])
    rw [va, sub_neg_eq_add]; exact this.trans (by norm_num)
  obtain ⟨f1, -, e1⟩ := op_sub hp.fh fa (k1.trans (by linarith only [big']))
  have e1' := r1 e1 k1
  have k2 := tri2 e1' k1
  rw [sub_add_cancel] at k2
  have C1 : |val (word 0x401ca4b3055ee191)| ≤ 72 / 10 := by rw [vc, abs_of_pos (by positivity)]; norm_num
  have k3 := mul_le' k2 C1
  obtain ⟨f2, q, e2, e3⟩ := maD_ok b f1 fc fh k3 (show |val (word 0xbfe0000000000000)| ≤ 1 by rw [vh, abs_neg]; norm_num [abs_of_pos]) (by linarith only [big, s0]) (by linarith only [big])
  have e2' := r1 e2 k3
  have k4 := tri2 e2' k3
  rw [sub_add_cancel] at k4
  have k5 := tri2 k4 (show |val (word 0xbfe0000000000000)| ≤ 1 by rw [vh, abs_neg]; norm_num [abs_of_pos])
  have e3' := r1 e3 k5
  unfold sqP sqC
  set v := maD b (p.1 - word 0xbfe3600000000000) (word 0x401ca4b3055ee191) (word 0xbfe0000000000000)
  have V : |val v - ((Z + 155 / 256) * (8062388144103825 / 2 ^ 50) - 1 / 2)| ≤ 1 / 2 ^ 43 := by
    have := tri3 e3' e2' (mul_le' (tri2 e1' hZ) C1)
    rw [vh, vc, va] at this
    rw [show val v - (q + -(1 / 2)) + (q - val (p.1 - word 0xbfe3600000000000) * (8062388144103825 / 2 ^ 50)) +
      (val (p.1 - word 0xbfe3600000000000) - (val p.1 - -(155 / 256)) + (val p.1 - Z)) * (8062388144103825 / 2 ^ 50) =
      val v - ((Z + 155 / 256) * (8062388144103825 / 2 ^ 50) - 1 / 2) by ring] at this
    refine this.trans ?_
    norm_num
  obtain ⟨V0, V1⟩ := abs_le.1 V
  obtain ⟨i, i8, hi, hc, fk, vk⟩ := F32.rintK (K := 8) (by norm_num) f2 (by norm_num at V0 ⊢; linarith only [V0, h0]) (by norm_num at V1 ⊢; linarith only [V1, h1])
  refine ⟨i, i8, hc, ?_⟩
  obtain ⟨i0, i1⟩ := abs_le.1 hi
  have R1 : |zR i Z| ≤ 1 + 1 / 2 ^ 40 := by
    rw [zR, abs_le]
    norm_num at V0 V1 ⊢
    interval_cases i <;> constructor <;> norm_num at i0 i1 ⊢ <;> linarith only [V0, V1, i0, i1]
  refine ⟨R1, ?_⟩
  change Fin64 (v + word 0x4338000000000000 - word 0x4338000000000000) at fk
  change val (v + word 0x4338000000000000 - word 0x4338000000000000) = _ at vk
  set k := v + word 0x4338000000000000 - word 0x4338000000000000
  -- the center is exact
  have O : Fin64 (maD b k (word 0x3fc1e00000000000) (word 0xbfe1240000000000)) ∧ val (maD b k (word 0x3fc1e00000000000) (word 0xbfe1240000000000)) = (286 * i - 1097) / 2048 := by
    have g1 : ∀ m : ℤ, |m| < 2 ^ 53 → OnGrid ((m : ℝ) / 2048) := fun m hm => by
      have := onGrid_of_int m (-11) hm (by norm_num)
      rwa [show (m : ℝ) * 2 ^ (-11 : ℤ) = m / 2048 by norm_num [div_eq_mul_inv]] at this
    have i8' : (i : ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.1 i8
    have i0' : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have e1 : val k * val (word 0x3fc1e00000000000) = ((286 * i : ℤ) : ℝ) / 2048 := by rw [vk, vs]; push_cast; ring
    have e2 : ((286 * i : ℤ) : ℝ) / 2048 + val (word 0xbfe1240000000000) = ((286 * i - 1097 : ℤ) : ℝ) / 2048 := by rw [vb]; push_cast; ring
    have a1 : |((286 * i : ℤ) : ℝ) / 2048| ≤ 2 := by push_cast; rw [abs_le]; constructor <;> linarith only [i8', i0']
    have a2 : |((286 * i - 1097 : ℤ) : ℝ) / 2048| ≤ 2 := by push_cast; rw [abs_le]; constructor <;> linarith only [i8', i0']
    have G2 := g1 (286 * i - 1097) (by rw [abs_lt]; omega)
    have r : ((286 * i - 1097 : ℤ) : ℝ) / 2048 = (286 * i - 1097) / 2048 := by push_cast; ring
    cases b
    · obtain ⟨f, v, -⟩ := op_mul fk fs (by rw [e1]; linarith only [a1, big'])
      rw [e1, roundAt_of_onGrid (g1 _ (by rw [abs_lt]; omega))] at v
      obtain ⟨f', v', -⟩ := op_add f fb (by rw [v, e2]; linarith only [a2, big'])
      rw [v, e2, roundAt_of_onGrid G2, r] at v'
      exact ⟨f', v'⟩
    · have f := fma_fin fk fs fb (by rw [e1, e2]; exact a2.trans (le_trans (by linarith only [big]) big900))
      have v := fma_val f
      rw [e1, e2, roundAt_of_onGrid G2, r] at v
      exact ⟨f, v⟩
  obtain ⟨fo, vo⟩ := O
  set o := maD b k (word 0x3fc1e00000000000) (word 0xbfe1240000000000)
  have zc : |Z - (286 * i - 1097) / 2048| ≤ 699 / 10000 := by
    have p : (0 : ℝ) < 8062388144103825 / 2 ^ 49 := by positivity
    rw [zR, abs_mul, abs_of_pos p] at R1
    norm_num at R1 ⊢; linarith only [R1]
  have d1 : |val p.1 - val o| ≤ 7 / 100 := by
    have := tri2 hZ zc
    rw [show val p.1 - Z + (Z - (286 * i - 1097) / 2048) = val p.1 - val o by rw [vo]; ring] at this
    exact this.trans (by norm_num)
  obtain ⟨g1, -, t1⟩ := op_sub hp.fh fo (d1.trans (by linarith only [big']))
  have t1' : |val (p.1 - o) - (val p.1 - val o)| ≤ if i = 3 ∨ i = 4 then 1 / 2 ^ 57 + 1 / 2 ^ 80 else 0 := by
    split_ifs with h
    · rw [(op_sub hp.fh fo (d1.trans (by linarith only [big']))).2.1]
      exact half d1 (by norm_num)
    · rw [(op_sub hp.fh fo (d1.trans (by linarith only [big']))).2.1, sub_grid (onGrid_val hp.fh) (j := 286 * i - 1097) (by rw [vo]; push_cast; ring) ?_
        (d1.trans_lt (by norm_num)), sub_self, abs_zero]
      obtain ⟨z0, z1⟩ := abs_le.1 (tri2 hZ zc)
      rw [show val p.1 - Z + (Z - (286 * i - 1097) / 2048) = val p.1 - (286 * i - 1097) / 2048 by ring] at z0 z1
      rw [le_abs]
      interval_cases i <;> first | (exfalso; omega) | (right; norm_num at z1 ⊢; linarith only [z1]) | (left; norm_num at z0 ⊢; linarith only [z0])
  have d2 := tri2 (tri2 (t1'.trans (show _ ≤ (1 : ℝ) / 2 ^ 56 by split_ifs <;> norm_num)) d1) hp.l
  rw [sub_add_cancel] at d2
  obtain ⟨g2, -, t2⟩ := op_add g1 hp.fl (d2.trans (by linarith only [big', s0]))
  have t2' : |val (p.1 - o + p.2) - (val (p.1 - o) + val p.2)| ≤ 1 / 2 ^ 57 + 1 / 2 ^ 80 := by
    rw [(op_add g1 hp.fl (d2.trans (by linarith only [big', s0]))).2.1]; exact half d2 (by norm_num)
  have d3 := tri2 t2' d2
  rw [sub_add_cancel] at d3
  have D : |val (word 0x402ca4b3055ee191)| ≤ 14322 / 1000 := by rw [vd, abs_of_pos (by positivity)]; norm_num
  have d4 := mul_le' d3 D
  obtain ⟨g3, -, t3⟩ := op_mul g2 fd (d4.trans (by linarith only [big', s0]))
  have t3' := r1 t3 d4
  refine ⟨g3, ?_⟩
  have := tri2 t3' (mul_le' (tri3 t2' t1' hp.e) D)
  rw [show ∀ w : ℝ, w - val (p.1 - o + p.2) * val (word 0x402ca4b3055ee191) + (val (p.1 - o + p.2) - (val (p.1 - o) + val p.2) + (val (p.1 - o) - (val p.1 - val o)) +
    (val p.1 + val p.2 - Z)) * val (word 0x402ca4b3055ee191) = w - zR i Z from fun w => by rw [zR, vo, vd]; ring] at this
  refine this.trans ?_
  rw [zW]
  split_ifs <;> norm_num

end Mathri.Special.BesselN.F64
