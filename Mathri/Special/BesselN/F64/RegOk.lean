/-
`reg_ok`: what the comparisons of `regK` say of `n` and `x`. All the operations have a relative error of at most `2^-52`, and the limits of
the regions have margins of `2^-16` and more.
-/
module

public import Mathri.Special.BesselN.F64.Fn
public import Mathri.Special.BesselN.F64.Border
public import Mathri.Special.BesselN.F64.Run
import Mathri.Complex.Err
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.BesselN Mathri.Special.BesselJ.F64 Mathri.Complex
open Mathri.IR.SL (word Ctx)
open Border (Ph)

set_option exponentiation.threshold 2000

/-! ## The values -/

def rgC (x : Binary64) : Binary64 := if word 0x4630000000000000 < x then word 0x4630000000000000 else x
def rgS (n x : Binary64) : Binary64 := (rgC x - n) * (rgC x + n)
def rgM (n : Binary64) : Binary64 := if n * n * (n * n) < word 0x40f447c4f7b7cd52 then word 0x40f447c4f7b7cd52 else n * n * (n * n)
def rgH (n : Binary64) : Binary64 := rgM n * word 0x409b2071c71c71c7
def rgT (s : Binary64) : Binary64 := if word 0 < -s then -s else word 0
def rgE (n t : Binary64) : Binary64 := t * t * t * (word 0x4014000000000000 * t + n * n)
def rgF (n : Binary64) : Binary64 := word 0x407ff00000000000 * (n * n * (n * n)) * (n * n)

/-- A product, and its negation as an operand. -/
private theorem mulN_w {g : ℕ → Binary64} (s : String) (x y : Va) : Wp g (B.mul s x y) fun v => v.at g = x.at g * y.at g ∧ v.neg.at g = -(x.at g * y.at g) := fun n t h =>
  have := mul_w s x y n t h
  ⟨this, congrArg Neg.neg this⟩

private theorem reg_ker : kerOk 2 [] (fun a _ => regK a) = true := by decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem reg_ev (m x : Binary64) : (kerP 2 4 regK).evalP rw32 (.cons (t := .f64) x (.cons (t := .f64) m .nil)) =
    tupD 4 [rgS m x * rgS m x * rgS m x, rgH m, rgE m (rgT (rgS m x)), rgF m] := by
  obtain ⟨r, hr, e⟩ := kerP_eval (k := 4) reg_ker (as := [m, x]) (ρ := .cons (t := .f64) x (.cons (t := .f64) m .nil)) rfl rfl
    (P := fun r => r = [rgS m x * rgS m x * rgS m x, rgH m, rgE m (rgT (rgS m x)), rgF m]) fun g h1 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, at_v, show List.range 2 = [0, 1] from rfl] at h1
    obtain ⟨a0, a1⟩ := h1
    show Wp g (regK [.v 0, .v 1]) _
    unfold regK
    refine (mul_w _ _ _).bind fun n2 h2 => (sel_w _ _ _ _ _).bind fun c hc => (sub_w _ _ _).bind fun d hd => (add_w _ _ _).bind fun a ha => (mulN_w _ _ _).bind fun s hs =>
      (mul_w _ _ _).bind fun q hq => (mul_w _ _ _).bind fun s3 h3 => (mul_w _ _ _).bind fun n4 h4 => (sel_w _ _ _ _ _).bind fun h hh => (mul_w _ _ _).bind fun h' hh' =>
      (sel_w _ _ _ _ _).bind fun t ht => (mul_w _ _ _).bind fun u hu => (mul_w _ _ _).bind fun w hw => (mul_w _ _ _).bind fun v hv => (add_w _ _ _).bind fun y hy =>
      (mul_w _ _ _).bind fun e he => (mul_w _ _ _).bind fun f hf => (mul_w _ _ _).bind fun f' hf' => .ret ?_
    have S : s.at g = rgS m x := by rw [hs.1, ha, hd, hc]; simp only [at_v, at_c, a0, a1]; rfl
    have M : n2.at g = m * m := by rw [h2, at_v, a0]
    have S' : s.neg.at g = -rgS m x := by rw [hs.2, ← hs.1, S]
    have T : t.at g = rgT (rgS m x) := by rw [ht, S', at_c]; rfl
    simp only [List.map_cons, List.map_nil]
    rw [h3, hq, S, hh', hh, h4, M, he, hw, hu, hy, hv, T, M, hf', hf, h4, M]
    rfl
  rw [e, hr]

/-! ## The errors -/

/-- A relative error of at most `i·2^-52`. -/
private def E (a : Binary64) (X : ℝ) (i : ℕ) : Prop := Rel a X (i / 2 ^ 52)

/-- 0, or of a size between `2^-m` and `2^m`. -/
private def G (X : ℝ) (m : ℕ) : Prop := X = 0 ∨ 1 / 2 ^ m ≤ |X| ∧ |X| ≤ 2 ^ m

private theorem G.nml {X : ℝ} {m : ℕ} (h : G X m) (hm : m ≤ 1000) : X = 0 ∨ Nml X := h.imp id fun ⟨a, b⟩ => by
  have t : (2 : ℝ) ^ m ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) hm
  have t' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ m := one_div_le_one_div_of_le (by positivity) t
  exact ⟨le_trans (by norm_num) (t'.trans a), (b.trans t).trans (by norm_num)⟩

private theorem G.mul {X Y : ℝ} {m k : ℕ} (h : G X m) (h' : G Y k) : G (X * Y) (m + k) := by
  rcases h with rfl | ⟨a, b⟩
  · exact .inl (zero_mul _)
  rcases h' with rfl | ⟨c, d⟩
  · exact .inl (mul_zero _)
  refine .inr ⟨?_, ?_⟩
  · rw [abs_mul, pow_add, ← one_div_mul_one_div]; exact mul_le_mul a c (by positivity) (abs_nonneg _)
  · rw [abs_mul, pow_add]; exact mul_le_mul b d (abs_nonneg _) (by positivity)

private theorem E.mul {a b : Binary64} {X Y : ℝ} {i j m k : ℕ} (ha : E a X i) (hb : E b Y j) (hX : G X m) (hY : G Y k) (hi : i ≤ 64) (hj : j ≤ 64) (hm : m + k ≤ 1000) :
    E (a * b) (X * Y) (i + j + 1) := by
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have i1 : (i : ℝ) ≤ 64 := by exact_mod_cast hi
  have j1 : (j : ℝ) ≤ 64 := by exact_mod_cast hj
  have p : (i : ℝ) * j ≤ 4096 := by nlinarith only [i0, j0, i1, j1]
  have e : (i : ℝ) / 2 ^ 52 * (j / 2 ^ 52) = i * j / 2 ^ 104 := by ring
  refine Rel.mul ha hb (by positivity) ?_ ((hX.mul hY).nml hm) ?_
  · rw [e]; norm_num; linarith only [i1, j1, p]
  · rw [e]; push_cast; norm_num; linarith only [i1, j1, p]

private theorem word_E {w : ℕ} {q : ℚ} (h : decodes w q = true) : E (word w) q 0 := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, by rw [show val (word w) = _ from v]; simp⟩

private theorem E.add {a b : Binary64} {X Y : ℝ} {i m : ℕ} (ha : E a X i) (hb : E b Y i) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hi : i ≤ 64) (hG : G (X + Y) m) (hm : m ≤ 1000) :
    E (a + b) (X + Y) (i + 1) := by
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have i1 : (i : ℝ) ≤ 64 := by exact_mod_cast hi
  refine Rel.add ha hb (mul_nonneg hX hY) (by norm_num; linarith only [i1]) (hG.nml hm) ?_
  push_cast; norm_num; linarith only [i1]

private theorem E.mono {a : Binary64} {X : ℝ} {i j : ℕ} (h : E a X i) (hij : i ≤ j) : E a X j :=
  Rel.mono h (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))

private theorem E.near {a : Binary64} {X : ℝ} {i : ℕ} (h : E a X i) (X0 : 0 ≤ X) (hi : i ≤ 64) : X * (1 - 1 / 2 ^ 40) ≤ val a ∧ val a ≤ X * (1 + 1 / 2 ^ 40) := by
  have e := abs_le.1 h.2
  rw [abs_of_nonneg X0] at e
  have i1 : (i : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 40 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (i : ℝ) ≤ 64 := by exact_mod_cast hi
    norm_num; linarith only [this]
  have := mul_le_mul_of_nonneg_right i1 X0
  exact ⟨by linarith only [e.1, this], by linarith only [e.2, this]⟩

/-! ## `s` -/

section
variable {m x : Binary64} {n : ℕ}

/-- A difference with an integer is 0, or not small. -/
private theorem diff {X : ℝ} (hg : OnGrid X) (h0 : 0 ≤ X) (h1 : X ≤ 2 ^ 100) (n2 : 2 ≤ n) (nt : n ≤ 2 ^ 31) : G (X - n) 101 := by
  have a : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have b : (n : ℝ) ≤ 2147483648 := by exact_mod_cast nt
  by_cases e : X - n = 0
  · exact .inl e
  refine .inr ⟨?_, abs_le.2 ⟨by norm_num; linarith only [h0, b], by norm_num at h1 ⊢; linarith only [h1, a]⟩⟩
  rcases lt_or_ge X 1 with h | h
  · rw [abs_of_neg (by linarith only [h, a])]; norm_num; linarith only [h, a]
  · obtain ⟨k, hk⟩ := exists_int_of_le hg 0 (by rw [zpow_zero, abs_of_nonneg h0]; exact h)
    have hk' : X * 2 ^ 52 = k := by
      rw [hk, mul_assoc, show (2 : ℝ) ^ (0 - 52 : ℤ) * 2 ^ 52 = 1 by norm_num, mul_one]
    have z : (k - n * 2 ^ 52 : ℤ) ≠ 0 := fun h => e (by
      have : (k : ℝ) = n * 2 ^ 52 := by exact_mod_cast sub_eq_zero.1 h
      rw [← hk'] at this; have := mul_right_cancel₀ (by positivity) this; rw [this, sub_self])
    have o : (1 : ℝ) ≤ |(k : ℝ) - n * 2 ^ 52| := by exact_mod_cast Int.one_le_abs z
    rw [← hk', ← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52)] at o
    norm_num at o ⊢; linarith only [o]

private theorem s_ok (n2 : 2 ≤ n) (nt : n ≤ 2 ^ 31) (fm : Fin64 m) (vm : val m = n) (fc : Fin64 x) (x0 : 0 < val x) (x1 : val x ≤ 2 ^ 100) :
    E ((x - m) * (x + m)) (val x ^ 2 - n ^ 2) 3 ∧ G (val x ^ 2 - n ^ 2) 202 := by
  have a : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have b : (n : ℝ) ≤ 2147483648 := by exact_mod_cast nt
  have g := diff (onGrid_val fc) x0.le x1 n2 nt
  have g' : G (val x + n) 101 := .inr (by
    rw [abs_of_pos (by linarith only [x0, a])]
    norm_num at x1 ⊢; exact ⟨by linarith only [x0, a], by linarith only [b, x1]⟩)
  have e0 : ∀ {z : Binary64}, Fin64 z → E z (val z) 0 := fun h => ⟨h, by simp⟩
  have p : E (x + m) (val x + n) 1 := by
    have := (e0 fc).add (e0 fm) x0.le (by rw [vm]; linarith only [a]) (by norm_num) (by rw [vm]; exact g') (by norm_num)
    rwa [vm] at this
  have q : E (x - m) (val x - n) 1 := by
    refine Rel.of_op (k := 0) (z := val x - val m) (by norm_num) (by rw [vm]; simp) (g.nml (by norm_num))
      (fun h => ⟨sub_fin fc fm h, sub_val (sub_fin fc fm h)⟩) (by norm_num)
  rw [show val x ^ 2 - (n : ℝ) ^ 2 = (val x - n) * (val x + n) by ring]
  exact ⟨q.mul p g g' (by norm_num) (by norm_num) (by norm_num), g.mul g'⟩

/-! ## The regions -/

private theorem c100 : Fin64 (word 0x4630000000000000) ∧ val (word 0x4630000000000000) = 2 ^ 100 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4630000000000000) (q := 2 ^ 100) (by decide +kernel)
  exact ⟨f, v.trans (by push_cast; rfl)⟩

private theorem z0 : Fin64 (word 0) ∧ val (word 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, v.trans Rat.cast_zero⟩

/-- The limit `h`: that of the larger of `n⁴` and the constant. -/
private theorem h_ok (n2 : 2 ≤ n) (nt : n ≤ 2 ^ 31) (fm : Fin64 m) (vm : val m = n) :
    E (m * m) (n * n) 1 ∧ G ((n : ℝ) * n) 62 ∧ E (m * m * (m * m)) (n ^ 4) 3 ∧ G ((n : ℝ) ^ 4) 124 ∧
    Fin64 (rgH m) ∧ (n : ℝ) ^ 4 * (7635497415111111 / 4398046511104) * (1 - 1 / 2 ^ 38) ≤ val (rgH m) ∧ 2854205414696617 / 34359738368 * (7635497415111111 / 4398046511104) * (1 - 1 / 2 ^ 38) ≤ val (rgH m) ∧
      (val (rgH m) ≤ (n : ℝ) ^ 4 * (7635497415111111 / 4398046511104) * (1 + 1 / 2 ^ 38) ∧ 2854205414696617 / 34359738368 ≤ (n : ℝ) ^ 4 * (1 + 1 / 2 ^ 40) ∨
        val (rgH m) ≤ 2854205414696617 / 34359738368 * (7635497415111111 / 4398046511104) * (1 + 1 / 2 ^ 38) ∧ (n : ℝ) ^ 4 * (1 - 1 / 2 ^ 40) ≤ 2854205414696617 / 34359738368) := by
  have a : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have b : (n : ℝ) ≤ 2147483648 := by exact_mod_cast nt
  have n0 : (0 : ℝ) < n := by linarith only [a]
  have em : E m n 0 := ⟨fm, by rw [vm]; simp⟩
  have gn : G (n : ℝ) 31 := .inr (by rw [abs_of_pos n0]; exact ⟨le_trans (by norm_num) a, b.trans (by norm_num)⟩)
  have e2 : E (m * m) (n * n) 1 := em.mul em gn gn (by norm_num) (by norm_num) (by norm_num)
  have g2 : G ((n : ℝ) * n) 62 := gn.mul gn
  have e4 : E (m * m * (m * m)) (n * n * (n * n)) 3 := e2.mul e2 g2 g2 (by norm_num) (by norm_num) (by norm_num)
  have g4 : G ((n : ℝ) * n * (n * n)) 124 := g2.mul g2
  have N40 : (0 : ℝ) < n ^ 4 := by positivity
  rw [show (n : ℝ) * n * (n * n) = n ^ 4 by ring] at e4 g4
  refine ⟨e2, g2, e4, g4, ?_⟩
  have eC : E (word 0x40f447c4f7b7cd52) _ 0 := word_E (q := 2854205414696617 / 34359738368) (by decide +kernel)
  have eK : E (word 0x409b2071c71c71c7) _ 0 := word_E (q := 7635497415111111 / 4398046511104) (by decide +kernel)
  have gK : G ((7635497415111111 / 4398046511104 : ℚ) : ℝ) 11 := .inr (by push_cast; rw [abs_of_pos (by norm_num)]; norm_num)
  have gC : G ((2854205414696617 / 34359738368 : ℚ) : ℝ) 17 := .inr (by push_cast; rw [abs_of_pos (by norm_num)]; norm_num)
  have n4 := e4.near N40.le (by norm_num)
  have hC : val (word 0x40f447c4f7b7cd52) = 2854205414696617 / 34359738368 := by
    have := eC.2; simp only [Nat.cast_zero, zero_div, zero_mul] at this
    rw [sub_eq_zero.1 (abs_nonpos_iff.1 this)]; push_cast; rfl
  unfold rgH rgM
  have L := lt_iff e4.1 eC.1
  rw [hC] at L
  split_ifs with c
  · have c := L.1 c
    have r := eC.mul eK gC gK (by norm_num) (by norm_num) (by norm_num)
    have k := r.near (by push_cast; norm_num) (by norm_num)
    push_cast at k
    exact ⟨r.1, by linarith only [k.1, c, n4.1, N40], by linarith only [k.1], .inr ⟨by linarith only [k.2], by linarith only [c, n4.1]⟩⟩
  · have c := not_lt.1 (fun h => c (L.2 h))
    have r := e4.mul eK g4 gK (by norm_num) (by norm_num) (by norm_num)
    have k := r.near (by push_cast; positivity) (by norm_num)
    push_cast at k
    exact ⟨r.1, by linarith only [k.1, N40], by linarith only [k.1, c, n4.2, N40], .inl ⟨by linarith only [k.2, N40], by linarith only [c, n4.2]⟩⟩

/-- `t`, for `U = max(-S, 0)`. -/
private theorem t_ok {s : Binary64} {S : ℝ} (es : E s S 3) (gs : G S 202) : E (rgT s) (max (-S) 0) 3 ∧ G (max (-S) 0) 202 := by
  have k := abs_le.1 es.2
  have L := lt_iff z0.1 (neg_fin es.1)
  rw [z0.2, val_neg es.1] at L
  unfold rgT
  rcases lt_or_ge S 0 with h | h
  · rw [abs_of_neg h] at k
    rw [max_eq_left (by linarith only [h]), ite_eq_left (L.2 (by have := k.2; norm_num at this; linarith only [this, h]))]
    exact ⟨Rel.neg es, gs.imp (fun e => by rw [e, neg_zero]) (fun e => by rw [abs_neg]; exact e)⟩
  · rw [abs_of_nonneg h] at k
    rw [max_eq_right (by linarith only [h]), ite_eq_right (fun q => by have := L.1 q; have := k.1; norm_num at this; linarith only [this, h, ‹0 < -val s›])]
    exact ⟨⟨z0.1, by rw [z0.2]; simp⟩, .inl rfl⟩

private theorem e_ok {s : Binary64} {S : ℝ} (n2 : 2 ≤ n) (nt : n ≤ 2 ^ 31) (fm : Fin64 m) (vm : val m = n) (es : E s S 3) (gs : G S 202) (hS : -(n : ℝ) ^ 2 ≤ S) :
    let P := max (-S) 0 ^ 3 * (5 * max (-S) 0 + (n : ℝ) ^ 2)
    Fin64 (rgE m (rgT s)) ∧ Fin64 (rgF m) ∧ P * (1 - 1 / 2 ^ 40) ≤ val (rgE m (rgT s)) ∧ val (rgE m (rgT s)) ≤ P * (1 + 1 / 2 ^ 40) ∧
      (n : ℝ) ^ 6 * 511 * (1 - 1 / 2 ^ 40) ≤ val (rgF m) ∧ val (rgF m) ≤ (n : ℝ) ^ 6 * 511 * (1 + 1 / 2 ^ 40) := by
  dsimp only
  obtain ⟨e2, g2, e4, g4, -⟩ := h_ok n2 nt fm vm
  obtain ⟨et, gt⟩ := t_ok es gs
  have a : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have U0 : 0 ≤ max (-S) 0 := le_max_right _ _
  have U1 : max (-S) 0 ≤ (n : ℝ) ^ 2 := max_le (by linarith only [hS]) (by positivity)
  generalize max (-S) 0 = U at et gt U0 U1 ⊢
  have e5 : E (word 0x4014000000000000) _ 0 := word_E (q := 5) (by decide +kernel)
  have g5 : G ((5 : ℚ) : ℝ) 3 := .inr (by push_cast; rw [abs_of_pos (by norm_num)]; norm_num)
  have eF : E (word 0x407ff00000000000) _ 0 := word_E (q := 511) (by decide +kernel)
  have gF : G ((511 : ℚ) : ℝ) 9 := .inr (by push_cast; rw [abs_of_pos (by norm_num)]; norm_num)
  have q := (et.mul et gt gt (by norm_num) (by norm_num) (by norm_num)).mul et (gt.mul gt) gt (by norm_num) (by norm_num) (by norm_num)
  have n22 : (n : ℝ) ^ 2 ≤ 2 ^ 62 := by
    rcases g2 with h | h
    · have := sq_nonneg (n : ℝ); rw [sq, h]; positivity
    · rw [sq]; exact (le_abs_self _).trans h.2
  have n4 : (4 : ℝ) ≤ n ^ 2 := by nlinarith only [a]
  have y := (e5.mul et g5 gt (by norm_num) (by norm_num) (by norm_num)).add (e2.mono (by norm_num)) (by push_cast; positivity) (by positivity) (by norm_num) (m := 65) (.inr (by
    push_cast; rw [abs_of_pos (by positivity), ← sq]
    norm_num at n22 ⊢; exact ⟨by linarith only [n4, U0], by linarith only [n22, U1]⟩)) (by norm_num)
  have gy : G (((5 : ℚ) : ℝ) * U + n * n) 65 := .inr (by
    push_cast; rw [abs_of_pos (by positivity), ← sq]
    norm_num at n22 ⊢; exact ⟨by linarith only [n4, U0], by linarith only [n22, U1]⟩)
  have e := q.mul y ((gt.mul gt).mul gt) gy (by norm_num) (by norm_num) (by norm_num)
  have f := (eF.mul e4 gF g4 (by norm_num) (by norm_num) (by norm_num)).mul e2 (gF.mul g4) g2 (by norm_num) (by norm_num) (by norm_num)
  have ke := e.near (by push_cast; positivity) (by norm_num)
  have kf := f.near (by push_cast; positivity) (by norm_num)
  rw [show U * U * U * (((5 : ℚ) : ℝ) * U + n * n) = U ^ 3 * (5 * U + (n : ℝ) ^ 2) by push_cast; ring] at ke
  rw [show ((511 : ℚ) : ℝ) * (n : ℝ) ^ 4 * (n * n) = n ^ 6 * 511 by push_cast; ring] at kf
  exact ⟨e.1, f.1, ke.1, ke.2, kf.1, kf.2⟩

/-- The statement for `x ≤ 2^100`. -/
private theorem low (n2 : 2 ≤ n) (nt : n ≤ 2 ^ 31) (fm : Fin64 m) (vm : val m = n) (fx : Fin64 x) (x0 : 0 < val x) (x1 : val x ≤ 2 ^ 100) :
    let s := (x - m) * (x + m); let S := val x ^ 2 - (n : ℝ) ^ 2
    (¬ s * s * s < rgH m → 524 ^ 3 < S ^ 3 ∧ n ^ 4 * 1736 < S ^ 3) ∧ (s * s * s < rgH m → n ≤ 15 → val x ≤ 55 / 2) ∧
      (16 ≤ n → s * s * s < rgH m → S ^ 3 < n ^ 4 * ((if n = 16 then 2201 else 1737 : ℚ) : ℝ)) ∧
      (rgE m (rgT s) < rgF m → val x < n → Ph n (val x) < n ^ 6 * (1023 / 2)) ∧ (¬ rgE m (rgT s) < rgF m → val x < n ∧ n ^ 6 * 510 < Ph n (val x)) := by
  intro s S
  have a : (2 : ℝ) ≤ n := by exact_mod_cast n2
  obtain ⟨es, gs⟩ := s_ok n2 nt fm vm fx x0 x1
  obtain ⟨-, -, -, -, fh, h1, h2, h3⟩ := h_ok n2 nt fm vm
  have e3 := (es.mul es gs gs (by norm_num) (by norm_num) (by norm_num)).mul es (gs.mul gs) gs (by norm_num) (by norm_num) (by norm_num)
  have L := lt_iff e3.1 fh
  have hS : -(n : ℝ) ^ 2 ≤ S := by have := sq_nonneg (val x); linarith only [this]
  obtain ⟨fe, ff, k1, k2, k3, k4⟩ := e_ok n2 nt fm vm es gs hS
  have L' := lt_iff fe ff
  have N4 : (0 : ℝ) < n ^ 4 := by positivity
  have N6 : (0 : ℝ) < n ^ 6 := by positivity
  have r3 : |val (s * s * s) - S ^ 3| ≤ 1 / 2 ^ 40 * |S ^ 3| := by
    have := e3.2
    rw [show S * S * S = S ^ 3 by ring] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have neg : S ^ 3 ≤ 0 → val (s * s * s) ≤ 0 := fun h => by
    rw [abs_of_nonpos h] at r3; have := (abs_le.1 r3).2; linarith only [this, h]
  have pos : 0 < S ^ 3 → S ^ 3 * (1 - 1 / 2 ^ 40) ≤ val (s * s * s) ∧ val (s * s * s) ≤ S ^ 3 * (1 + 1 / 2 ^ 40) := fun h => by
    rw [abs_of_pos h] at r3; have := abs_le.1 r3; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have lt_n : val x < n → S < 0 := fun h => by have := pow_lt_pow_left₀ h x0.le two_ne_zero; linarith only [this]
  have ph : S < 0 → max (-S) 0 ^ 3 * (5 * max (-S) 0 + (n : ℝ) ^ 2) = Ph n (val x) := fun h => by
    rw [max_eq_left (by linarith only [h]), Ph]; simp only [S]; ring
  refine ⟨fun h => ?_, fun h hn => ?_, fun hn h => ?_, fun h hx => ?_, fun h => ?_⟩
  · have h := not_lt.1 (fun q => h (L.2 q))
    have p : 0 < S ^ 3 := by
      by_contra q; linarith only [neg (not_lt.1 q), h, h2]
    have := (pos p).2
    exact ⟨by linarith only [this, h, h2], by linarith only [this, h, h1, N4]⟩
  · have h := L.1 h
    by_contra q
    have q := not_le.1 q
    have b : (n : ℝ) ≤ 15 := by exact_mod_cast hn
    have s1 : 2125 / 4 ≤ S := by
      have u := pow_le_pow_left₀ (by norm_num) q.le 2
      have v := pow_le_pow_left₀ (by linarith only [a]) b 2
      simp only [S]; linarith only [u, v]
    have s3 := pow_le_pow_left₀ (by norm_num) s1 3
    have n4 := pow_le_pow_left₀ (by linarith only [a]) b 4
    have := (pos (lt_of_lt_of_le (by norm_num) s3)).1
    rcases h3 with ⟨u, -⟩ | ⟨u, -⟩
    · linarith only [u, n4, this, h, s3]
    · linarith only [u, this, h, s3]
  · have h := L.1 h
    rcases le_or_gt (S ^ 3) 0 with p | p
    · refine p.trans_lt (mul_pos N4 ?_); split_ifs <;> norm_num
    have := (pos p).1
    rcases h3 with ⟨u, -⟩ | ⟨u, v⟩
    · split_ifs <;> push_cast <;> linarith only [this, h, u, N4]
    · have : n = 16 := by
        by_contra q
        have w : (17 : ℝ) ≤ n := by exact_mod_cast (by omega : 17 ≤ n)
        have := pow_le_pow_left₀ (by norm_num) w 4
        linarith only [v, this]
      rw [ite_eq_left this, this]; push_cast
      linarith only [‹S ^ 3 * (1 - 1 / 2 ^ 40) ≤ val (s * s * s)›, h, u]
  · have h := L'.1 h
    rw [ph (lt_n hx)] at k1
    linarith only [h, k1, k4, N6]
  · have h := not_lt.1 (fun q => h (L'.2 q))
    have hx : val x < n := by
      by_contra q
      have : 0 ≤ S := by have := pow_le_pow_left₀ (by linarith only [a]) (not_lt.1 q) 2; simp only [S]; linarith only [this]
      rw [max_eq_right (by linarith only [this])] at k2
      norm_num at k2; linarith only [k2, h, k3, N6]
    rw [ph (lt_n hx)] at k2
    exact ⟨hx, by linarith only [h, k2, k3, N6]⟩

/-- **The region test.** -/
theorem reg_ok (n2 : 2 ≤ n) (nt : n ≤ 2 ^ 31) (fm : Fin64 m) (vm : val m = n) (fx : Fin64 x) (x0 : 0 < val x) :
    ∃ s3 h e f, (kerP 2 4 regK).evalP rw32 (.cons x (.cons m .nil)) = tupD 4 [s3, h, e, f] ∧
      (¬ s3 < h → 524 ^ 3 < (val x ^ 2 - n ^ 2) ^ 3 ∧ n ^ 4 * 1736 < (val x ^ 2 - n ^ 2) ^ 3) ∧
      (s3 < h → n ≤ 15 → val x ≤ 55 / 2) ∧
      (16 ≤ n → s3 < h → (val x ^ 2 - n ^ 2) ^ 3 < n ^ 4 * ((if n = 16 then 2201 else 1737 : ℚ) : ℝ)) ∧
      (16 ≤ n → s3 < h → e < f → val x < n → Ph n (val x) < n ^ 6 * (1023 / 2)) ∧
      (16 ≤ n → s3 < h → ¬ e < f → val x < n ∧ n ^ 6 * 510 < Ph n (val x)) := by
  refine ⟨_, _, _, _, reg_ev m x, ?_⟩
  have L := lt_iff c100.1 fx
  rw [c100.2] at L
  by_cases c : 2 ^ 100 < val x
  · have e : rgS m x = (word 0x4630000000000000 - m) * (word 0x4630000000000000 + m) := by rw [rgS, rgC, ite_eq_left (L.2 c)]
    rw [e]
    obtain ⟨h1, h2, h3, -⟩ := low n2 nt fm vm c100.1 (by rw [c100.2]; positivity) (by rw [c100.2])
    rw [c100.2] at h1 h2 h3
    have b : (n : ℝ) ≤ 2147483648 := by exact_mod_cast nt
    have b2 := pow_le_pow_left₀ (Nat.cast_nonneg _) b 2
    have b4 := pow_le_pow_left₀ (Nat.cast_nonneg _) b 4
    have S0 : (2 : ℝ) ^ 199 ≤ (2 ^ 100) ^ 2 - n ^ 2 := by norm_num at b2 ⊢; linarith only [b2]
    have no : ¬ (word 0x4630000000000000 - m) * (word 0x4630000000000000 + m) * ((word 0x4630000000000000 - m) * (word 0x4630000000000000 + m)) *
        ((word 0x4630000000000000 - m) * (word 0x4630000000000000 + m)) < rgH m := fun q => by
      rcases le_or_gt n 15 with w | w
      · exact absurd (h2 q w) (by norm_num)
      · have r := h3 w q
        have t := pow_le_pow_left₀ (by positivity) S0 3
        have u : (n : ℝ) ^ 4 * ((if n = 16 then 2201 else 1737 : ℚ) : ℝ) ≤ n ^ 4 * 2201 := mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (by positivity)
        have v := t.trans_lt (r.trans_le u)
        norm_num at v b4; linarith only [v, b4]
    refine ⟨fun _ => ?_, fun q => absurd q no, fun _ q => absurd q no, fun _ q => absurd q no, fun _ q => absurd q no⟩
    have m1 : (2 ^ 100 : ℝ) ^ 2 - n ^ 2 ≤ val x ^ 2 - n ^ 2 := sub_le_sub_right (pow_le_pow_left₀ (by positivity) c.le 2) _
    have m3 := pow_le_pow_left₀ (le_trans (by positivity) S0) m1 3
    exact ⟨(h1 no).1.trans_le m3, (h1 no).2.trans_le m3⟩
  · have e : rgS m x = (x - m) * (x + m) := by rw [rgS, rgC, ite_eq_right (fun q => c (L.1 q))]
    rw [e]
    obtain ⟨h1, h2, h3, h4, h5⟩ := low n2 nt fm vm fx x0 (not_lt.1 c)
    exact ⟨h1, h2, h3, fun _ _ => h4, fun _ _ => h5⟩

end

end Mathri.Special.BesselN.F64
