/-
The sum `P·cos - Q·sin` as computed: `osW_ok`.
-/
module

public import Mathri.Special.BesselN.F64.OsCs
import Mathri.Special.BesselN.F64.LomErr
import Mathri.Special.BesselN.F64.PairErr
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The normalization of a sum, exact or not. -/
private theorem nrm_near {a l : Binary64} {A L eA eL : ℝ} (ha : Nr a A eA (11 / 10)) (hl : Nr l L eL (1 / 10 ^ 4)) (h2 : eL ≤ 1 / 10 ^ 6) (hA : |val a| ≤ 109 / 100) :
    Fin64 (nrmD (a, l)).1 ∧ Fin64 (nrmD (a, l)).2 ∧ |val (nrmD (a, l)).1| ≤ 11 / 10 ∧ |val (nrmD (a, l)).2| ≤ 1 / 2 ^ 52 ∧
      |val (nrmD (a, l)).1 + val (nrmD (a, l)).2 - (val a + val l)| ≤ 2 / 10 ^ 4 / 2 ^ 53 := by
  have l1 : |val l| ≤ 102 / 10 ^ 6 := hl.bd.trans (by linarith only [h2])
  have big : (2 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 1000))
  have t0 := tri2 hA l1
  obtain ⟨f1, -, e1⟩ := op_add ha.f hl.f (t0.trans (le_trans (by norm_num) big))
  have r1 : |val (a + l) - (val a + val l)| ≤ 10902 / 10000 / 2 ^ 53 := by linarith only [e1, t0]
  have s1 : |val (a + l) - val a| ≤ 103 / 10 ^ 6 := by
    have := tri2 r1 l1
    rw [show val (a + l) - (val a + val l) + val l = val (a + l) - val a by ring] at this; linarith only [this]
  obtain ⟨f2, -, e2⟩ := op_sub f1 ha.f (s1.trans (le_trans (by norm_num) big))
  have r2 : |val (a + l - a) - (val (a + l) - val a)| ≤ 104 / 10 ^ 6 / 2 ^ 53 := by linarith only [e2, s1]
  have s2 : |val l - val (a + l - a)| ≤ 1091 / 1000 / 2 ^ 53 := by
    have := (abs_sub _ _).trans (add_le_add r1 r2)
    rw [abs_sub_comm, show val (a + l - a) - val l = - (-(val (a + l) - (val a + val l)) - (val (a + l - a) - (val (a + l) - val a))) by ring, abs_neg]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]; linarith only [r1, r2]
  obtain ⟨f3, -, e3⟩ := op_sub hl.f f2 (s2.trans (le_trans (by norm_num) big))
  have r3 : |val (l - (a + l - a)) - (val l - val (a + l - a))| ≤ 1 / 10 ^ 6 / 2 ^ 53 := by linarith only [e3, s2]
  refine ⟨f1, f3, ?_, ?_, ?_⟩
  · have := tri2 r1 t0; rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  · have := tri2 r3 s2; rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  · have := (abs_sub _ _).trans (add_le_add r3 r2)
    change |val (a + l) + val (l - (a + l - a)) - (val a + val l)| ≤ _
    rw [show val (a + l) + val (l - (a + l - a)) - (val a + val l) = val (l - (a + l - a)) - (val l - val (a + l - a)) - (val (a + l - a) - (val (a + l) - val a)) by ring]
    exact this.trans (by norm_num)

variable {j : BitVec 32} {f : Binary64 × Binary64} {φ : ℝ}

/-- The cosine as three terms. -/
private theorem cos_ok (b : Bool) (H : Ent (osT j 0) (osT j 1) (osT j 2) (osT j 3) (Real.sin φ) (Real.cos φ)) (f1 : Fin64 f.1) (f2 : Fin64 f.2) (h1 : |val f.1| ≤ 1 / 80) (h2 : |val f.2| ≤ 1 / 2 ^ 59) :
    Fin64 (osV b j f).1 ∧ Fin64 (osV b j f).2 ∧ |val (osV b j f).1| ≤ 1014 / 1000 ∧ |val (osV b j f).2| ≤ 102 / 100 / 2 ^ 53 ∧ ∃ L, Nr (osLo b j f) L (1 / 1000 / 2 ^ 53) (81 / 10 ^ 6) ∧
      |val (osV b j f).1 + val (osV b j f).2 + L - Real.cos (φ + (val f.1 + val f.2))| ≤ 2 / 1000 / 2 ^ 53 := by
  obtain ⟨g0, g1, g2, g3⟩ := H.f
  have hp : Pb (osPr b j f) _ _ _ _ := prd_err b g0 f1 H.h1 h1 (by norm_num) (by norm_num)
  have pr1 : |val (osPr b j f).1| ≤ 1251 / 10 ^ 5 := hp.h.trans (by norm_num)
  have pr2 : |val (osPr b j f).2| ≤ 13 / 1000 / 2 ^ 53 := hp.l.trans (by norm_num)
  have pe : |val (osPr b j f).1 + val (osPr b j f).2 - val (osT j 0) * val f.1| ≤ 1 / 2 ^ 300 := hp.e
  have big : (2 : ℝ) ≤ 2 ^ 900 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 900))
  have big' : (2 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 1000))
  have np : |val (-(osPr b j f).1)| ≤ 1251 / 10 ^ 5 := by rw [val_neg hp.fh, abs_neg]; exact pr1
  obtain ⟨v1, v2, v3, v4⟩ := t2s_spec g2 (neg_fin hp.fh) (H.h2.trans (by linarith only [big])) (np.trans (le_trans (by norm_num) big))
  have vs := tri2 H.h2 np
  obtain ⟨-, -, ve⟩ := op_add g2 (neg_fin hp.fh) (vs.trans (le_trans (by norm_num) big'))
  have hv : val (osT j 2 + -(osPr b j f).1) = val (t2s (osT j 2) (-(osPr b j f).1)).1 := rfl
  rw [hv] at ve
  have ve' : |val (osV b j f).1 - (val (osT j 2) + val (-(osPr b j f).1))| ≤ 1013 / 1000 / 2 ^ 53 := ve.trans (by linarith only [vs])
  have V1 := tri2 ve' vs
  rw [sub_add_cancel] at V1
  have v4' : val (osV b j f).1 + val (osV b j f).2 = val (osT j 2) + val (-(osPr b j f).1) := v4
  have V2 : |val (osV b j f).2| ≤ 102 / 100 / 2 ^ 53 := by
    rw [show val (osV b j f).2 = -(val (osV b j f).1 - (val (osT j 2) + val (-(osPr b j f).1))) by linear_combination v4', abs_neg]
    exact ve'.trans (by norm_num)
  have C := osCm_ok b f1 h1
  have S := osSm_ok b f1 h1
  have T0 := Nr.self g0 H.h1
  have T2 := Nr.self g2 H.h2
  have a1 := (Nr.self g3 H.h4).sub (Nr.self hp.fl pr2) (E := 1 / 10 ^ 9 / 2 ^ 53) (M := 6 / 10 / 2 ^ 53) ((abs_sub _ _).trans ((add_le_add H.h4 pr2).trans (by norm_num))) (by norm_num) (by norm_num)
  have a2 := T0.mul (Nr.self f2 h2) (E := 1 / 10 ^ 9 / 2 ^ 53) (M := 2 / 100 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)
  have a3 := (Nr.self g1 H.h3).ma b (Nr.self f1 h1) a2 (E := 1 / 10 ^ 8 / 2 ^ 53) (M := 3 / 100 / 2 ^ 53) ((tri2 (mul_le' H.h3 h1) a2.m).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have a4 := a1.sub a3 (E := 1 / 10 ^ 7 / 2 ^ 53) (M := 63 / 100 / 2 ^ 53) ((abs_sub _ _).trans ((add_le_add a1.m a3.m).trans (by norm_num))) (by norm_num) (by norm_num)
  have b1 := T2.mul C (E := 5 / 10 ^ 4 / 2 ^ 53) (M := 8 / 10 ^ 5) (by norm_num) (by norm_num) (by norm_num)
  have b2 := T0.mul S (E := 21 / 10 ^ 5 / 2 ^ 53) (M := 4 / 10 ^ 7) (by norm_num) (by norm_num) (by norm_num)
  have b3 := b1.sub b2 (E := 8 / 10 ^ 4 / 2 ^ 53) (M := 805 / 10 ^ 7) ((abs_sub _ _).trans ((add_le_add b1.m b2.m).trans (by norm_num))) (by norm_num) (by norm_num)
  have l := a4.add b3 (E := 1 / 1000 / 2 ^ 53) (M := 81 / 10 ^ 6) ((tri2 a4.m b3.m).trans (by norm_num)) (by norm_num) (by norm_num)
  refine ⟨v1, v2, V1.trans (by norm_num), V2, _, l, ?_⟩
  rw [v4', val_neg hp.fh]
  have q := (abs_sub _ _).trans (add_le_add (os_cos H.h1 H.h2 H.h3 H.h4 H.hs H.hc h1 h2) pe)
  refine le_trans (le_of_eq ?_) (q.trans (by norm_num))
  congr 1
  change _ + -val (osPr b j f).1 + _ - _ = _ - (val (osPr b j f).1 + val (osPr b j f).2 - _)
  ring

/-- The sine. -/
private theorem sin_ok (b : Bool) (H : Ent (osT j 0) (osT j 1) (osT j 2) (osT j 3) (Real.sin φ) (Real.cos φ)) (f1 : Fin64 f.1) (h1 : |val f.1| ≤ 1 / 80) (h2 : |val f.2| ≤ 1 / 2 ^ 59) :
    Nr (osSn b j f) (Real.sin (φ + (val f.1 + val f.2))) (157 / 100 / 2 ^ 53) 1 := by
  obtain ⟨g0, g1, g2, g3⟩ := H.f
  have C := osCm_ok b f1 h1
  have S := osSm_ok b f1 h1
  have T0 := Nr.self g0 H.h1
  have T2 := Nr.self g2 H.h2
  have b1 := T0.mul C (E := 5 / 10 ^ 4 / 2 ^ 53) (M := 8 / 10 ^ 5) (by norm_num) (by norm_num) (by norm_num)
  have b2 := T2.mul S (E := 21 / 10 ^ 5 / 2 ^ 53) (M := 4 / 10 ^ 7) (by norm_num) (by norm_num) (by norm_num)
  have b3 := b1.add b2 (E := 8 / 10 ^ 4 / 2 ^ 53) (M := 805 / 10 ^ 7) ((tri2 b1.m b2.m).trans (by norm_num)) (by norm_num) (by norm_num)
  have b4 := T2.ma b (Nr.self f1 h1) b3 (E := 27 / 1000 / 2 ^ 53) (M := 126 / 10 ^ 4) ((tri2 (mul_le' H.h2 h1) b3.m).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have o := os_sin H.h1 H.h2 H.h3 H.h4 H.hs H.hc h1 h2
  have m := tri2 o (Real.abs_sin_le_one (φ + (val f.1 + val f.2)))
  rw [sub_add_cancel] at m
  have e : ∀ s x y : ℝ, s + x + y = x + y + s := fun _ _ _ => by ring
  rw [e] at o m
  exact (b4.add T0 (E := 104 / 100 / 2 ^ 53) (M := 1001 / 1000) (m.trans (by norm_num)) (by norm_num) (by norm_num)).near o (by norm_num) (Real.abs_sin_le_one _)

/-- **The sum.** -/
theorem osW_ok (b : Bool) {P Q : Binary64} (H : Ent (osT j 0) (osT j 1) (osT j 2) (osT j 3) (Real.sin φ) (Real.cos φ)) (f1 : Fin64 f.1) (f2 : Fin64 f.2) (h1 : |val f.1| ≤ 1 / 80)
    (h2 : |val f.2| ≤ 1 / 2 ^ 59) (fP : Fin64 P) (hP : |val P| ≤ 91 / 10 ^ 5) (fQ : Fin64 Q) (hQ : |val Q| ≤ 113 / 10 ^ 4) :
    Fin64 (osW b j f P Q).1 ∧ Fin64 (osW b j f P Q).2 ∧ |val (osW b j f P Q).1| ≤ 11 / 10 ∧ |val (osW b j f P Q).2| ≤ 1 / 2 ^ 52 ∧
      |val (osW b j f P Q).1 + val (osW b j f P Q).2 - ((1 + val P) * Real.cos (φ + (val f.1 + val f.2)) - val Q * Real.sin (φ + (val f.1 + val f.2)))| ≤ 487 / 10000 / 2 ^ 53 := by
  obtain ⟨v1, v2, V1, V2, L, l, c⟩ := cos_ok b H f1 f2 h1 h2
  have s := sin_ok b H f1 h1 h2
  have c1 := (Nr.self v1 V1).add l (E := 102 / 100 / 2 ^ 53) (M := 1015 / 1000) ((tri2 V1 l.m).trans (by norm_num)) (by norm_num) (by norm_num)
  have c2 := c1.near (z' := Real.cos (φ + (val f.1 + val f.2))) (e' := 103 / 100 / 2 ^ 53) (E := 205 / 100 / 2 ^ 53) (by
    have := (abs_sub _ _).trans (add_le_add c V2)
    rw [show ∀ a b c d : ℝ, a + b + c - d - b = a + c - d from fun _ _ _ _ => by ring] at this
    exact this.trans (by norm_num)) (by norm_num) (Real.abs_cos_le_one _)
  have q := (s.mul (Nr.self fQ hQ) (E := 2905 / 10 ^ 5 / 2 ^ 53) (M := 113 / 10 ^ 4) (by norm_num) (by norm_num) (by norm_num)).neg
  have e := c2.ma b (Nr.self fP hP) q (E := 451 / 10 ^ 4 / 2 ^ 53) (M := 1222 / 10 ^ 5) ((tri2 (mul_le' c2.m hP) q.m).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have big : (2 : ℝ) ≤ 2 ^ 900 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 900))
  have big' : (2 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 1000))
  have ebd := e.bd
  obtain ⟨w1, w2, w3, w4⟩ := t2s_spec v1 e.f (V1.trans (le_trans (by norm_num) big)) (ebd.trans (le_trans (by norm_num) big))
  have ws := tri2 V1 ebd
  obtain ⟨-, -, we⟩ := op_add v1 e.f (ws.trans (le_trans (by norm_num) big'))
  have wv : ∀ y : Binary64, val ((osV b j f).1 + y) = val (t2s (osV b j f).1 y).1 := fun _ => rfl
  rw [wv] at we
  have we' := we.trans (show _ ≤ (103 : ℝ) / 100 / 2 ^ 53 by linarith only [ws])
  have W1 := tri2 we' ws
  rw [sub_add_cancel] at W1
  set E' := maD b ((osV b j f).1 + osLo b j f) P (-(osSn b j f * Q)) with hE'
  have w4' : val (osW2 b j f P Q).1 + val (osW2 b j f P Q).2 = val (osV b j f).1 + val E' := w4
  have W2 : |val (osW2 b j f P Q).2| ≤ 103 / 100 / 2 ^ 53 := by
    rw [show val (osW2 b j f P Q).2 = -(val (osW2 b j f P Q).1 - (val (osV b j f).1 + val E')) by linear_combination w4', abs_neg]
    exact we'
  have k1 := (Nr.self v2 V2).add l (E := 11 / 10 ^ 4 / 2 ^ 53) (M := 811 / 10 ^ 7) ((tri2 V2 l.m).trans (by norm_num)) (by norm_num) (by norm_num)
  have k2 := (Nr.self w2 W2).add k1 (E := 13 / 10 ^ 4 / 2 ^ 53) (M := 1 / 10 ^ 4) ((tri2 W2 k1.m).trans (by norm_num)) (by norm_num) (by norm_num)
  have W1' : |val (osW2 b j f P Q).1| ≤ 109 / 100 := W1.trans (by norm_num)
  obtain ⟨n1, n2, n3, n4, n5⟩ := nrm_near (Nr.self w1 (W1'.trans (by norm_num))) k2 (by norm_num) W1'
  refine ⟨n1, n2, n3, n4, ?_⟩
  have n5' : |val (osW b j f P Q).1 + val (osW b j f P Q).2 - (val (osW2 b j f P Q).1 + val ((osW2 b j f P Q).2 + ((osV b j f).2 + osLo b j f)))| ≤ _ := n5
  have k2' : |val ((osW2 b j f P Q).2 + ((osV b j f).2 + osLo b j f)) - (val (osW2 b j f P Q).2 + (val (osV b j f).2 + L))| ≤ _ := k2.e
  have t := tri2 (tri3 n5' k2' e.e) c
  refine le_trans (le_of_eq ?_) (t.trans (by norm_num))
  congr 1
  linear_combination w4'

end Mathri.Special.BesselN.F64
