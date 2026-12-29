/-
The pairs of `tiny` for `1024 ≤ |ν|`, `2^-58 ≤ |ν|φ²`, `0 < φ ≤ 2^-26`, against the reals: with `c = 2^-s`, `ν sin²φ·c²` (`tV`), `b·c` (`tY`),
`Δ cos φ` (`tD`), and for any `t` near `T` the result near `T·sin φ/b`, times `c` for `0 < ν` (`tn_pairs`).
-/
module

public import Mathri.Special.Ellint3.F64.TinyPair
public import Mathri.Special.Ellint3.F64.TinyPre
public import Mathri.Special.Ellint3.F32.Value
import Mathri.Special.Ellint3.F64.TinyReal
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real Mathri.Special.Ellint3.F32 _root_.Real

set_option exponentiation.threshold 2000

/-- What does not depend on the rest. -/
private theorem kg_real {ν m φ c g : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (hn : 1024 ≤ |ν|) (h0 : 0 < φ) (h : φ ≤ 1 / 2 ^ 26) (c0 : 0 < c) (c1 : c ≤ 1)
    (cs : c = 1 ∨ 2 ^ 126 ≤ |ν| * φ ^ 2 * c ^ 2) (lo : 1 / 2 ^ 60 ≤ |ν| * φ ^ 2 * c ^ 2)
    (eg : |g - (1 + m - m / ν) * φ ^ 2| ≤ 1 / 2 ^ 48 * φ ^ 2 + 1 / 2 ^ 990) :
    |g - (1 + m - m / ν) * (sin φ ^ 2 * c ^ 2)| ≤ 9 / 8 / 2 ^ 58 * |ν * (sin φ ^ 2 * c ^ 2)| ∧
      |(1 + m - m / ν) * (sin φ ^ 2 * c ^ 2)| ≤ 1 / 2 ^ 8 * |ν * (sin φ ^ 2 * c ^ 2)| := by
  obtain ⟨-, s2, s0, s1, s3⟩ := tn_sin h0 h
  have n0 : 0 < |ν| := by linarith only [hn]
  have hQ : |m / ν| ≤ 1 / 1024 := by rw [abs_div, abs_of_nonneg m0, div_le_iff₀ n0]; linarith only [hn, m1]
  have hQ := abs_le.1 hQ
  have A0 : 0 ≤ 1 + m - m / ν := by linarith only [hQ.2, m0]
  have A1 : 1 + m - m / ν ≤ 3 := by linarith only [hQ.1, m1]
  generalize 1 + m - m / ν = A at *
  have p2 : φ ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ h0.le h 2).trans (by norm_num)
  have q0 := pow_pos h0 2
  have σ0 := pow_pos s0 2
  have c2 := pow_pos c0 2
  have c3 : c ^ 2 ≤ 1 := pow_le_one₀ c0.le c1
  have σ1 : sin φ ^ 2 ≤ φ ^ 2 := pow_le_pow_left₀ s0.le s1 2
  have s2' := abs_le.1 s2
  have q4 := mul_le_mul_of_nonneg_left p2 q0.le
  have σ2 : 99 / 100 * φ ^ 2 ≤ sin φ ^ 2 := by norm_num at s2' q4; linarith only [s2'.1, q4, q0]
  have dσ : φ ^ 2 - sin φ ^ 2 ≤ 1 / 2 ^ 53 * φ ^ 2 := by norm_num at s2' q4 ⊢; linarith only [s2'.1, q4, q0]
  have aT : |ν * (sin φ ^ 2 * c ^ 2)| = |ν| * (sin φ ^ 2 * c ^ 2) := by rw [abs_mul, abs_of_pos (mul_pos σ0 c2)]
  have aG : |A * (sin φ ^ 2 * c ^ 2)| = A * (sin φ ^ 2 * c ^ 2) := abs_of_nonneg (mul_nonneg A0 (mul_pos σ0 c2).le)
  have T1 := mul_le_mul_of_nonneg_right hn (mul_pos σ0 c2).le
  have T2 : 99 / 100 * (|ν| * φ ^ 2 * c ^ 2) ≤ |ν| * (sin φ ^ 2 * c ^ 2) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right σ2 c2.le) n0.le
    linarith only [this]
  have G1 := mul_le_mul_of_nonneg_right A1 (mul_pos σ0 c2).le
  refine ⟨?_, by rw [aT, aG]; linarith only [T1, G1, mul_pos σ0 c2]⟩
  rw [aT]
  have eg := abs_le.1 eg
  have Aφ := mul_le_mul_of_nonneg_right A1 q0.le
  have Aφ0 := mul_nonneg A0 q0.le
  have r990 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 60) := by norm_num
  rcases cs with rfl | cs
  · simp only [one_pow, mul_one] at *
    have d := mul_le_mul_of_nonneg_left dσ A0
    have d0 := mul_nonneg A0 (sub_nonneg.2 σ1)
    have t : 1013 * φ ^ 2 ≤ |ν| * sin φ ^ 2 := by linarith only [T1, σ2, q0]
    generalize |ν| * sin φ ^ 2 = T at *
    generalize |ν| * φ ^ 2 = W at *
    rw [abs_le]; norm_num at eg d r990 lo ⊢
    constructor <;> linarith only [eg.1, eg.2, d, d0, t, r990, lo, T2, Aφ, q0]
  · have G2 : A * (sin φ ^ 2 * c ^ 2) ≤ 3 * φ ^ 2 := G1.trans (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right σ0.le c3).trans σ1) (by norm_num))
    have G0 := mul_nonneg A0 (mul_pos σ0 c2).le
    generalize |ν| * (sin φ ^ 2 * c ^ 2) = T at *
    generalize |ν| * φ ^ 2 * c ^ 2 = W at *
    generalize A * (sin φ ^ 2 * c ^ 2) = G at *
    rw [abs_le]; norm_num at eg r990 cs p2 ⊢
    constructor <;> linarith only [eg.1, eg.2, G2, G0, r990, cs, T2, Aφ, Aφ0, q0, p2]

/-- `(1 + κ₁)(1 + κ₂)`. -/
private theorem rel_two {P Z R a : ℝ} (h1 : |P - Z| ≤ a * |Z|) (h2 : |Z - R| ≤ 1 / 2 ^ 81 * |R|) (a0 : 0 ≤ a) (a1 : a ≤ 1) : |P - R| ≤ (a + 1 / 2 ^ 80) * |R| := by
  have r := abs_nonneg R
  have b := abs_sub_abs_le_abs_sub Z R
  have c := mul_le_mul_of_nonneg_left (show |Z| ≤ (1 + 1 / 2 ^ 81) * |R| by linarith only [b, h2]) a0
  have d := mul_le_mul_of_nonneg_right a1 r
  have e := abs_sub_le P Z R
  norm_num at *; linarith only [h1, h2, c, d, e, r]

/-- **The pairs of `tiny`.** -/
theorem tn_pairs (b : Bool) {k n x : Binary64} (fk : Fin64 k) (fn : Fin64 n) (fx : Fin64 x) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) (hn : 1024 ≤ |val n|)
    (x0 : 0 < val x) (x1 : val x ≤ 1 / 2 ^ 26) (h : 1 / 2 ^ 58 ≤ |val n| * val x ^ 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ (c = 1 ∨ 2 ^ 62 ≤ bR (val n) (val k ^ 2) (sin (val x) ^ 2) * c) ∧ 0 < bR (val n) (val k ^ 2) (sin (val x) ^ 2) ∧
      (c = 1 ∨ 2 ^ 125 ≤ |val n| * (sin (val x) ^ 2 * c ^ 2)) ∧
      Wp (2 ^ 22) 2 132 (tV b (tPre n x).1 (tPre n x).2.1 (x * x)) (val n * (sin (val x) ^ 2 * c ^ 2)) ∧
      Wp (2 ^ 42 + 2 ^ 15) (9 / 8) 133 (tY b (d64 0 < n) (tK (tV b (tPre n x).1 (tPre n x).2.1 (x * x)) (tG k n x))) (bR (val n) (val k ^ 2) (sin (val x) ^ 2) * c) ∧
      Wp 2 (9 / 8) 1 (tD (tH k x)) (dl (val k ^ 2) (val x) * cos (val x)) ∧
      (∃ j : ℕ, j ≤ 961 ∧ Fin64 (tPre n x).2.2 ∧ val (tPre n x).2.2 = 2 ^ (-(j : ℤ))) ∧
      ∀ {t : Pair} {T kt : ℝ} {nt : ℕ}, Wp kt 5 nt t T → T ≠ 0 → 0 ≤ kt → kt ≤ 2 ^ 46 → nt ≤ 330 → ∃ o : Pair, o = tO b t
          (tY b (d64 0 < n) (tK (tV b (tPre n x).1 (tPre n x).2.1 (x * x)) (tG k n x))) (tPre n x).2.1 (x * x) ∧ Fin64 o.1 ∧ Fin64 o.2 ∧ |val o.1| ≤ 2 ^ 540 ∧ |val o.2| ≤ 2 ^ 540 ∧
        |(val o.1 + val o.2) * val (tPre n x).2.2 - sin (val x) * (T / bR (val n) (val k ^ 2) (sin (val x) ^ 2)) * (if 0 < val n then c else 1)| ≤
          (kt + 2 ^ 42 + 2 ^ 21) / 2 ^ 100 * |sin (val x) * (T / bR (val n) (val k ^ 2) (sin (val x) ^ 2)) * (if 0 < val n then c else 1)| := by
  obtain ⟨q, s, q1, s1, f1, fX, fi, v1, v1l, v1h, vX, X0, X1, Xs, vi⟩ := tPre_ok fn fx hn x0 x1 h
  generalize tPre n x = p at *
  obtain ⟨n1, X, iu⟩ := p
  simp only at *
  have ax := abs_of_pos x0
  obtain ⟨⟨f2, e2⟩, ⟨fh, eh⟩, fg, eg⟩ := tHG_ok fk fn fx k0 k1 hn (by rw [ax]; exact x1)
  generalize x * x = x2 at *
  generalize tH k x = hh at *
  generalize tG k n x = g at *
  have m0 := sq_nonneg (val k)
  have m1 : val k ^ 2 ≤ 1 := pow_le_one₀ k0 k1
  generalize val k ^ 2 = m at *
  have p0 : (d64 0 < n) ↔ 0 < val n := by rw [lt_iff z_ok.1 fn, z_ok.2]
  have dp : decide (d64 0 < n) = decide (0 < val n) := decide_eq_decide.2 p0
  rw [dp]
  generalize val n = ν at *
  generalize val x = φ at *
  obtain ⟨t1, t2, s0, sl, su⟩ := tn_sin x0 x1
  have E := tn_E m0 m1 x0 x1
  have P2 : (0 : ℝ) < 2 ^ q := by positivity
  have S2 : (0 : ℝ) < 2 ^ s := by positivity
  have hc : ∃ c : ℝ, c = 1 / 2 ^ s := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := hc
  have c0 : 0 < c := by rw [hc]; positivity
  have c1 : c ≤ 1 := by rw [hc]; exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) S2.le
  have e4 : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
  have NX : val n1 * val X ^ 2 = ν * (φ ^ 2 * c ^ 2) := by rw [v1, vX, hc, e4]; field_simp
  have Xp : 0 < val X := lt_of_lt_of_le (by positivity) X0
  have p2 : φ ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ x0.le x1 2).trans (by norm_num)
  have q0 := pow_pos x0 2
  have aNX : |ν| * φ ^ 2 * c ^ 2 = |val n1| * val X ^ 2 := by
    rw [← abs_of_pos (pow_pos Xp 2), ← abs_mul, NX, abs_mul, abs_of_pos (mul_pos q0 (pow_pos c0 2)), mul_assoc]
  have lo : 1 / 2 ^ 60 ≤ |ν| * φ ^ 2 * c ^ 2 := by
    rw [aNX]; have := mul_le_mul v1l (pow_le_pow_left₀ (by positivity) X0 2) (by positivity) (abs_nonneg _); norm_num at this ⊢; exact this
  have cs : c = 1 ∨ 2 ^ 126 ≤ |ν| * φ ^ 2 * c ^ 2 := by
    rcases Xs with rfl | t
    · left; rw [hc]; norm_num
    · right; rw [aNX]; have := mul_le_mul v1l (pow_le_pow_left₀ (by positivity) t 2) (by positivity) (abs_nonneg _); norm_num at this ⊢; exact this
  obtain ⟨g1, g2⟩ := kg_real m0 m1 hn x0 x1 c0 c1 cs lo eg
  have n0 : 0 < |ν| := by linarith only [hn]
  have c2 := pow_pos c0 2
  have σ0 := pow_pos s0 2
  have s99 : 99 / 100 * φ ^ 2 ≤ sin φ ^ 2 := by
    have := abs_le.1 t2; have q4 := mul_le_mul_of_nonneg_left p2 q0.le; norm_num at this q4; linarith only [this.1, q4, q0]
  -- `ν sin²φ`
  have V := tV_ok b f1 fX f2 v1l v1h X0 X1 q0.le p2 e2
  rw [NX] at V
  have aT : |ν * (sin φ ^ 2 * c ^ 2)| = |ν| * (sin φ ^ 2 * c ^ 2) := by rw [abs_mul, abs_of_pos (mul_pos σ0 c2)]
  have V := (V.tr (X := ν * (sin φ ^ 2 * c ^ 2)) (j := 2 ^ 21) (by
    rw [show ν * (φ ^ 2 * c ^ 2) * (1 - φ ^ 2 / 3) - ν * (sin φ ^ 2 * c ^ 2) = -(ν * c ^ 2 * (sin φ ^ 2 - φ ^ 2 * (1 - φ ^ 2 / 3))) by ring, abs_neg, abs_mul, aT, abs_mul, abs_of_pos c2]
    have a := mul_le_mul_of_nonneg_left (t2.trans (show _ ≤ 2 ^ 21 / 2 ^ 100 * sin φ ^ 2 by norm_num; linarith only [s99, q0])) (mul_pos n0 c2).le
    linarith only [a]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono (k' := 2 ^ 22) (l' := 2) (by norm_num) (by norm_num) le_rfl
  have T0 : ν * (sin φ ^ 2 * c ^ 2) ≠ 0 := mul_ne_zero (abs_pos.1 n0) (mul_pos σ0 c2).ne'
  -- `(ν - 1)(1 - m/ν) sin²φ`
  have K := tK_ok V T0 le_rfl fg g1 g2
  have Ke : ν * (sin φ ^ 2 * c ^ 2) - (1 + m - m / ν) * (sin φ ^ 2 * c ^ 2) = (ν - 1) * (1 - m / ν) * sin φ ^ 2 * (c * c) := by
    have := abs_pos.1 n0; field_simp; ring
  have N1 : 0 < 1 - m / ν := by
    have : |m / ν| ≤ 1 / 1024 := by rw [abs_div, abs_of_nonneg m0, div_le_iff₀ n0]; linarith only [hn, m1]
    linarith only [(abs_le.1 this).2]
  have pr : if decide (0 < ν) then 0 < (ν - 1) * (1 - m / ν) * sin φ ^ 2 * (c * c) else (ν - 1) * (1 - m / ν) * sin φ ^ 2 * (c * c) < 0 := by
    by_cases t : 0 < ν
    · rw [ite_eq_left (by simpa using t)]
      rw [abs_of_pos t] at hn
      have := mul_pos (by linarith only [hn] : 0 < ν - 1) N1; positivity
    · rw [ite_eq_right (by simpa using t)]
      have := mul_neg_of_neg_of_pos (by linarith only [not_lt.1 t] : ν - 1 < 0) N1
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos this σ0) (by positivity)
  rw [Ke] at K
  have Y := tY_ok b (decide (0 < ν)) K (by norm_num) pr
  have be : √|(ν - 1) * (1 - m / ν) * sin φ ^ 2 * (c * c)| = bR ν m (sin φ ^ 2) * c := by
    unfold bR
    rw [abs_mul, abs_mul, abs_of_pos σ0, abs_of_pos (mul_pos c0 c0), Real.sqrt_mul (by positivity), Real.sqrt_mul_self c0.le]
  rw [be] at Y
  have ne : (ν - 1) * (1 - m / ν) * sin φ ^ 2 * (c * c) ≠ 0 := by split_ifs at pr; exacts [pr.ne', pr.ne]
  have B0 : 0 < bR ν m (sin φ ^ 2) * c := by rw [← be]; exact Real.sqrt_pos.2 (abs_pos.2 ne)
  have b0 : 0 < bR ν m (sin φ ^ 2) := pos_of_mul_pos_left B0 c0.le
  have T2 : 99 / 100 * (|ν| * φ ^ 2 * c ^ 2) ≤ |ν| * (sin φ ^ 2 * c ^ 2) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s99 c2.le) n0.le
    linarith only [this]
  refine ⟨c, c0, c1, ?_, b0, ?_, V, Y, ?_, ?_, fun {t T kt nt} ht hT kt0 hkt hnt => ⟨_, rfl, ?_⟩⟩
  · rcases cs with t | t
    · exact .inl t
    · right
      rw [← be]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Ke]
      have a := abs_sub_abs_le_abs_sub (ν * (sin φ ^ 2 * c ^ 2)) ((1 + m - m / ν) * (sin φ ^ 2 * c ^ 2))
      rw [aT] at a g2
      refine le_trans ?_ a
      refine le_trans ?_ (sub_le_sub_left g2 _)
      norm_num at t ⊢
      linarith only [t, T2]
  · rcases cs with t | t
    · exact .inl t
    · right; norm_num at t ⊢; linarith only [t, T2]
  · refine tD_ok (H := (1 + m) * φ ^ 2 / 2) fh eh E.1 (by positivity) ?_
    have := mul_le_mul (show 1 + m ≤ 2 by linarith only [m1]) p2 q0.le zero_le_two
    norm_num at this ⊢; linarith only [this]
  · by_cases t : 0 < ν
    · refine ⟨q + s, by omega, fi, ?_⟩
      rw [vi, ite_eq_left t, zpow_neg, zpow_natCast, pow_add]; field_simp
    · refine ⟨q, by omega, fi, ?_⟩
      rw [vi, ite_eq_right t, zpow_neg, zpow_natCast]; field_simp
  · have o := tO_ok b ht Y hT B0.ne' hkt (by omega) fX f2 X0 X1 q0.le p2 e2
    have hk : kt + 2 ^ 42 + 2 ^ 19 ≤ 2 ^ 47 := by norm_num at hkt ⊢; linarith only [hkt]
    obtain ⟨o1, -⟩ := o.head_size hk (by norm_num)
    have oh := o.hi.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show nt + 133 + 65 ≤ 528 by omega))
    have ol := o.ln
    refine ⟨o.fh, o.fl, ?_, ?_, ?_⟩
    · norm_num at o1 oh ⊢; linarith only [o1, oh]
    · norm_num at ol oh ⊢; linarith only [ol, oh]
    have oe := o.err
    generalize tO b t _ X x2 = O at *
    generalize bR ν m (sin φ ^ 2) = β at *
    set F := (if 0 < ν then c else 1) with hF
    have F0 : 0 < F := by rw [hF]; split_ifs; exacts [c0, one_pos]
    have iF : val iu = F / 2 ^ q := by rw [vi, hF, hc]; split_ifs <;> field_simp
    have i0 : 0 < val iu := by rw [iF]; positivity
    have Z : T / (β * c) * (val X * (1 - φ ^ 2 / 6)) * val iu = φ * (1 - φ ^ 2 / 6) * (T / β) * F := by rw [iF, vX, hc]; field_simp
    have a1 : |(val O.1 + val O.2) * val iu - φ * (1 - φ ^ 2 / 6) * (T / β) * F| ≤ (kt + 2 ^ 42 + 2 ^ 19) / 2 ^ 100 * |φ * (1 - φ ^ 2 / 6) * (T / β) * F| := by
      rw [← Z, ← sub_mul, abs_mul, abs_mul (T / (β * c) * (val X * (1 - φ ^ 2 / 6)))]
      exact (mul_le_mul_of_nonneg_right oe (abs_nonneg _)).trans (mul_assoc _ _ _).le
    have a2 : |φ * (1 - φ ^ 2 / 6) * (T / β) * F - sin φ * (T / β) * F| ≤ 1 / 2 ^ 81 * |sin φ * (T / β) * F| := by
      rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_mul (sin φ * (T / β)), abs_mul (sin φ), ← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (abs_nonneg _)
      rw [abs_sub_comm, abs_of_pos s0]
      refine t1.trans ?_; norm_num; linarith only [su, s0]
    refine (rel_two a1 a2 (by positivity) ?_).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    · rw [div_le_one (by positivity)]; exact hk.trans (by norm_num)
    · rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith only

end Mathri.Special.Ellint3.F64
