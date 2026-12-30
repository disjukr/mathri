/-
Lommel's formula as `lomK` computes it: `lomK_ok`, an error of `A/2^12·2^-53·(|P| + |Q|) + 2^-65` before the last addition.
-/
module

public import Mathri.Special.BesselN.F64.LomPol
import Mathri.F64.Ops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Poly
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-! ## The values -/

section words
variable {g : ℕ → Binary64} (b : Bool)

instance chgo_grow (t : PV) : ∀ (l : List Va) (h : Va) (e : Option Va), Grow (chorn.go b t l h e)
  | [], h, e => inferInstanceAs (Grow (B.fast "" h (e.getD (.c 0))))
  | a :: l, h, e => by
    have := chgo_grow t l
    cases e <;> (unfold chorn.go; infer_instance)

theorem chgo_w (t : PV) : ∀ (l : List Va) (h : Va) (e : Option Va),
    Wp g (chorn.go b t l h e) fun v => v.at g = chD b (t.at g) (l.map (Va.at g)) (h.at g) (e.map (Va.at g))
  | [], h, e => by
    unfold chorn.go
    exact (fast_w _ _ _).mono fun v hv => by cases e <;> exact hv
  | a :: l, h, e => by
    have := chgo_grow b t l
    unfold chorn.go
    cases e with
    | none =>
      refine (prd_w _ _ _ _).bind fun p hp => (two_w _ _ _).bind fun s hs => (mul_w _ _ _).bind fun q hq => (add_w _ _ _).bind fun r hr =>
        (add_w _ _ _).bind fun d hd => Wp.bind (P := fun e' => e' = d) (.ret rfl) fun e' he => (chgo_w t l _ _).mono fun v hv => ?_
      rw [hv, he, Option.map_some, hd, hr, hq, ← at_fst s, ← at_snd s, hs, ← at_fst p, ← at_snd p, hp]; rfl
    | some e =>
      refine (prd_w _ _ _ _).bind fun p hp => (two_w _ _ _).bind fun s hs => (mul_w _ _ _).bind fun q hq => (add_w _ _ _).bind fun r hr =>
        (add_w _ _ _).bind fun d hd => (ma_w _ _ _ _ _).bind fun e' he => (chgo_w t l _ _).mono fun v hv => ?_
      rw [hv, Option.map_some, he, hd, hr, hq, ← at_fst s, ← at_snd s, hs, ← at_fst p, ← at_snd p, hp]; rfl

instance (c : List Va) (t : PV) : Grow (chorn b c t) := chgo_grow b t _ _ _

theorem chorn_w (c : List Va) (t : PV) : Wp g (chorn b c t) fun v => v.at g = polD b (c.map (Va.at g)) (t.at g) :=
  (chgo_w b t _ _ _).mono fun v hv => by
    rw [hv, polD, List.map_reverse, List.map_take]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases c[7]? <;> rfl

end words

private theorem grow_bind {α β : Type} {m : B α} {f : α → B β} (h1 : Grow m) (h2 : ∀ a, Grow (f a)) : Grow (m >>= f) := inferInstance

/-- `Wp.bind` for long programs: the search for instances grows too fast. -/
private theorem wpb {g : ℕ → Binary64} {α β : Type} {m : B α} {f : α → B β} {P : α → Prop} {R : β → Prop} (h : Wp g m P) (k : ∀ a, P a → Wp g (f a) R)
    (hf : ∀ a, Grow (f a) := by intro _; repeat' (first | refine grow_bind inferInstance fun _ => ?_ | infer_instance)) : Wp g (m >>= f) R := Wp.bind h k

/-- The pairs of `lomK` before the last addition: `f₁`, `f₀`, the pairs of `P` and `Q`, and `1/x` in the place that `o` says. -/
def lomV (b : Bool) (f1 f0 P Q i : Binary64 × Binary64) (o : Prop) [Decidable o] : Binary64 × Binary64 :=
  let one : Binary64 × Binary64 := (word 0x3ff0000000000000, word 0)
  padd (nrmD (pmul b (nrmD (pmul b P (if o then one else i))) f1)) (nrmD (pmul b (nrmD (pmul b Q (if o then i else one))) f0))

theorem lomK_w {g : ℕ → Binary64} (b : Bool) (x f1 g1 f0 g0 o : Va) (L : List Va) :
    Wp g (lomK b [x, f1, g1, f0, g0, o] L) fun r => r.map (Va.at g) =
      let i := recD b (x.at g)
      let t := nrmD (pmul b i i)
      let s := lomV b (f1.at g, g1.at g) (f0.at g, g0.at g) (polD b ((L.map (Va.at g)).take 8) t) (polD b ((L.map (Va.at g)).drop 8) t) i (word 0 < o.at g)
      [s.1 + s.2] := by
  unfold lomK
  refine wpb (div_w _ _ _) fun q hq => wpb (prd_w _ _ _ _) fun p hp => wpb (sub_w _ _ _) fun r1 h1 => wpb (sub_w _ _ _) fun r2 h2 =>
    wpb (div_w _ _ _) fun l hl => wpb (fast_w _ _ _) fun i hi => wpb (mdd_w _ _ _ _) fun t' ht' => wpb (nrm_w _ _) fun t ht =>
    wpb (chorn_w _ _ _) fun P hP => wpb (chorn_w _ _ _) fun Q hQ => wpb (sel_w _ _ _ _ _) fun ph hph => wpb (sel_w _ _ _ _ _) fun pl hpl =>
    wpb (sel_w _ _ _ _ _) fun qh hqh => wpb (sel_w _ _ _ _ _) fun ql hql => wpb (mdd_w _ _ _ _) fun P1 hP1 => wpb (nrm_w _ _) fun P2 hP2 =>
    wpb (mdd_w _ _ _ _) fun Q1 hQ1 => wpb (nrm_w _ _) fun Q2 hQ2 => wpb (mdd_w _ _ _ _) fun u1 hu1 => wpb (nrm_w _ _) fun u hu =>
    wpb (mdd_w _ _ _ _) fun v1 hv1 => wpb (nrm_w _ _) fun v hv => wpb (addP_w _ _ _) fun r hr => wpb (add_w _ _ _) fun z hz => .ret ?_
  have ei : i.at g = recD b (x.at g) := by
    rw [hi, hl, h2, h1, ← at_fst p, ← at_snd p, hp, hq]; rfl
  have et : t.at g = nrmD (pmul b (recD b (x.at g)) (recD b (x.at g))) := by rw [ht, ht', ei]
  have e1 : (PV.mk ph pl).at g = if word 0 < o.at g then (word 0x3ff0000000000000, word 0) else i.at g := by
    rw [at_mk, hph, hpl]; by_cases h : word 0 < o.at g
    · rw [ite_eq_left h]; exact Prod.ext (ite_eq_left h) (ite_eq_left h)
    · rw [ite_eq_right h]; exact Prod.ext (ite_eq_right h) (ite_eq_right h)
  have e2 : (PV.mk qh ql).at g = if word 0 < o.at g then i.at g else (word 0x3ff0000000000000, word 0) := by
    rw [at_mk, hqh, hql]; by_cases h : word 0 < o.at g
    · rw [ite_eq_left h]; exact Prod.ext (ite_eq_left h) (ite_eq_left h)
    · rw [ite_eq_right h]; exact Prod.ext (ite_eq_right h) (ite_eq_right h)
  rw [List.map_cons, List.map_nil, hz, ← at_fst r, ← at_snd r, hr, hv, hv1, hu, hu1, hQ2, hQ1, hP2, hP1, e1, e2, hP, hQ, et, ei, List.map_take, List.map_drop]
  rfl

/-! ## The errors -/

/-- A polynomial times `1/x` or 1. -/
theorem mulIv_ok (b : Bool) {P r : ℝ} {p i : Binary64 × Binary64} (h : |P| ≤ 2 ^ 23) (hp : Pb p P (|P| + |P| / 2 ^ 53 + 1 / 2 ^ 70) (|P| / 2 ^ 53 + 1 / 2 ^ 70) (1 / 2 ^ 70))
    (r0 : 0 ≤ r) (r1 : r ≤ 8 / 7) (hi : Pb i r (r * (1 + 1 / 2 ^ 50)) (r / 2 ^ 51) (r / 2 ^ 101)) :
    Pb (nrmD (pmul b p i)) (P * r) (|P * r| + |P * r| / 2 ^ 53 + 1 / 2 ^ 68) (|P * r| / 2 ^ 53 * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 68) (1 / 2 ^ 68) ∧ |P * r| ≤ 2 ^ 24 := by
  have P0 := abs_nonneg P
  have a : |P * r| = |P| * r := by rw [abs_mul, abs_of_nonneg r0]
  have a0 : 0 ≤ |P| * r := mul_nonneg P0 r0
  have a1 : |P| * r ≤ 2 ^ 23 * (8 / 7) := mul_le_mul h r1 r0 (by norm_num)
  have m := hp.mdd b hi (by linarith only [h, show (2 : ℝ) ^ 24 ≤ 2 ^ 64 by norm_num]) (by linarith only [h, show (2 : ℝ) ^ 24 ≤ 2 ^ 64 by norm_num])
    (by linarith only [r1, show (2 : ℝ) ^ 24 ≤ 2 ^ 64 by norm_num]) (by linarith only [r1, r0, show (2 : ℝ) ^ 24 ≤ 2 ^ 64 by norm_num])
  have T : (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 90 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 90 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3⟩ := T
  have m := m.mono (H' := 2 ^ 25) (L' := 9 * (|P| * r) / 2 ^ 53 + 1 / 2 ^ 69) (e' := 5 / 4 / 2 ^ 70) (by linarith only [a1, a0, r1, r0, T2])
    (by linarith only [a1, a0, r1, r0, T1]) (by linarith only [a1, a0, r1, r0, T1])
  have n := m.nrm2 (S := |P| * r + 5 / 4 / 2 ^ 70) (by linarith only [show (2 : ℝ) ^ 25 ≤ 2 ^ 900 by norm_num]) (by linarith only [a1, show (2 : ℝ) ^ 25 ≤ 2 ^ 900 by norm_num]) (by rw [a])
  rw [a]
  exact ⟨n.mono (by linarith only [a1, a0, T2]) (by linarith only [a1, a0, T3]) (by linarith only [a1, a0, T3]), by linarith only [a1]⟩

/-- Times the pair of a row: `E` bounds its error, `M` its second word. -/
theorem mulF_ok (b : Bool) {P F E M : ℝ} {p f : Binary64 × Binary64} (h : |P| ≤ 2 ^ 24) (hp : Pb p P (|P| + |P| / 2 ^ 53 + 1 / 2 ^ 68) (|P| / 2 ^ 53 * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 68) (1 / 2 ^ 68))
    (hF : |F| ≤ 3 / 2) (E0 : 0 ≤ E) (E1 : E ≤ 1 / 2 ^ 57) (M0 : 0 ≤ M) (M1 : M ≤ 1 / 64) (f1 : Fin64 f.1) (f2 : Fin64 f.2) (fe : |val f.1 + val f.2 - F| ≤ E) (fl : |val f.2| ≤ M) :
    Pb (nrmD (pmul b p f)) (P * F) (|P| * (13 / 8) + 1 / 2 ^ 60) (|P| / 2 ^ 51 + 1 / 2 ^ 66) (|P| * (E + 641 / 128 * M / 2 ^ 53) + 15 / 8 / 2 ^ 68) := by
  have P0 := abs_nonneg P
  have PE0 := mul_nonneg P0 E0
  have PM0 := mul_nonneg P0 M0
  have PE : |P| * E ≤ 2 ^ 24 * (1 / 2 ^ 57) := mul_le_mul h E1 E0 (by norm_num)
  have PM : |P| * M ≤ 2 ^ 24 * (1 / 64) := mul_le_mul h M1 M0 (by norm_num)
  have PF : |P * F| ≤ |P| * (3 / 2) := mul_le' le_rfl hF
  have fh : |val f.1| ≤ 25 / 16 := by
    have := tri3 fe hF (ng fl)
    rw [show val f.1 + val f.2 - F + F + -val f.2 = val f.1 by ring] at this
    linarith only [this, E1, M1]
  have q : Pb f F (25 / 16) M E := ⟨f1, f2, fh, fl, fe⟩
  have big : (2 : ℝ) ^ 26 ≤ 2 ^ 64 := by norm_num
  have m := hp.mdd2 b q (.inl ⟨hp.h.trans (by linarith only [h, big]), fh.trans (by linarith only [big])⟩)
    ((mul_le' hp.h fh).trans (by linarith only [h, show (2 : ℝ) ^ 26 ≤ 2 ^ 1000 by norm_num]))
    (by linarith only [h, show (2 : ℝ) ^ 26 ≤ 2 ^ 1001 by norm_num]) (by linarith only [h, PM, PM0, M1, show (2 : ℝ) ^ 26 ≤ 2 ^ 990 by norm_num])
    (by linarith only [h, show (2 : ℝ) ^ 26 ≤ 2 ^ 990 by norm_num])
  have T : (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 90 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 90 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3⟩ := T
  have m := m.mono (H' := 2 ^ 26) (L' := |P| * M * (1 + 1 / 2 ^ 48) + 5 * |P| / 2 ^ 53 + 1 / 2 ^ 67) (e' := |P| * E * (1 + 1 / 2 ^ 48) + |P| * M * (4 + 1 / 2 ^ 20) / 2 ^ 53 + 7 / 4 / 2 ^ 68)
    (by linarith only [h, T2]) (by linarith only [h, PM, PM0, P0, M1, M0, T1]) (by linarith only [h, PM, PM0, PE, PE0, P0, M1, M0, E1, E0, T1])
  have n := m.nrm2 (S := |P| * (25 / 16) + 1 / 2 ^ 62) (by linarith only [show (2 : ℝ) ^ 26 ≤ 2 ^ 900 by norm_num]) (by linarith only [h, PM, show (2 : ℝ) ^ 26 ≤ 2 ^ 900 by norm_num])
    (by linarith only [PF, PE, PE0, PM, PM0, h, P0, M1, E1, mul_le_mul_of_nonneg_left E1 P0, mul_le_mul_of_nonneg_left M1 P0])
  exact n.mono (by linarith only [h, P0, T2]) (by linarith only [h, P0, PM0, T3, mul_le_mul_of_nonneg_left M1 P0]) (by linarith only [h, P0, PM0, PE0, PE, PM, T3])

end Mathri.Special.BesselN.F64
