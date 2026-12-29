/-
**The transition region of the binary32 `jv` and `yv`**, the rounding: for `6 ≤ a ≤ 2^24` and `S = D·q²` in `[-1.5875, 3.1186]`,
`q = a^(-2/3)`, `trV` is `√q` times the polynomial of the program's cell at `S` and `q`, within `√q·2.1e-9` (`Y`) or `√q·5e-10` (`J`) (`trV_ok`).
-/
module

public import Mathri.Special.BesselJV.F32.Num
public import Mathri.Special.BesselJV.F32.FnRest
public import Mathri.Special.BesselJV.F32.Tab
import Mathri.Special.BesselJV.F32.Cells
import Mathri.Special.BesselN.F32.TrnRoot
import Mathri.Special.BesselK.F32.Small
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

/-- `q = a^(-2/3)`. -/
theorem q_ex {a : ℝ} (h1 : 6 ≤ a) (h2 : a ≤ 2 ^ 24) : ∃ q : ℝ, 0 < q ∧ q ^ 3 * a ^ 2 = 1 ∧ q ≤ 303 / 1000 ∧ 1 / 2 ^ 16 ≤ q := by
  have n0 : 0 < a ^ 2 := by have : 0 < a := by linarith only [h1]
                            positivity
  have e : ((1 / a ^ 2) ^ (((3 : ℕ) : ℝ)⁻¹)) ^ 3 = 1 / a ^ 2 := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have q0 : 0 < (1 / a ^ 2) ^ (((3 : ℕ) : ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
  generalize (1 / a ^ 2) ^ (((3 : ℕ) : ℝ)⁻¹) = q at *
  have a1 := pow_le_pow_left₀ (by norm_num) h1 2
  have b := pow_le_pow_left₀ (by linarith only [h1]) h2 2
  refine ⟨q, q0, by rw [e]; field_simp, le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_,
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) q0.le ?_⟩
  · rw [e, div_le_iff₀ n0]; norm_num at a1 ⊢; linarith only [a1]
  · rw [e, le_div_iff₀ n0]; norm_num at b ⊢; linarith only [b]

private theorem wK : (Fin64 (f64w 0x3fe461d59ae78a99) ∧ |val (f64w 0x3fe461d59ae78a99) - 100 / 157| ≤ 1 / 10 ^ 16) ∧
    (Fin64 (f64w 0x3fe05f26142472b7) ∧ |val (f64w 0x3fe05f26142472b7) - (100 / 157 * (27 / 17) - 1 / 2)| ≤ 1 / 10 ^ 16) ∧
    (Fin64 (f64w 0x401a666666666666) ∧ |val (f64w 0x401a666666666666) - 33 / 5| ≤ 1 / 10 ^ 15) ∧
    Fin64 (f64w 0xbff0000000000000) ∧ val (f64w 0xbff0000000000000) = -1 := by
  obtain ⟨f1, v1⟩ := wq_ok (w := 0x3fe461d59ae78a99) (q := 0x1461d59ae78a99 / 2 ^ 53) (by decide +kernel)
  obtain ⟨f2, v2⟩ := wq_ok (w := 0x3fe05f26142472b7) (q := 0x105f26142472b7 / 2 ^ 53) (by decide +kernel)
  obtain ⟨f3, v3⟩ := wq_ok (w := 0x401a666666666666) (q := 0x1a666666666666 / 2 ^ 50) (by decide +kernel)
  obtain ⟨f4, v4⟩ := wq_ok (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  refine ⟨⟨f1, ?_⟩, ⟨f2, ?_⟩, ⟨f3, ?_⟩, f4, by rw [v4]; norm_num⟩
  · rw [v1, abs_le]; constructor <;> norm_num
  · rw [v2, abs_le]; constructor <;> norm_num
  · rw [v3, abs_le]; constructor <;> norm_num

/-- The number of the cell and the two places. -/
private theorem args (fma : Bool) {a d : Binary64} (fa : Fin64 a) (fd : Fin64 d) (a6 : 6 ≤ val a) (a24 : val a ≤ 2 ^ 24) {q D : ℝ}
    (hq : 0 < q) (h3 : q ^ 3 * val a ^ 2 = 1) (q1 : q ≤ 303 / 1000) (q2 : 1 / 2 ^ 16 ≤ q) (hd : Re (val d) D (1 / 2 ^ 51))
    (hS : D = 0 ∨ 1 / 2 ^ 60 ≤ |D|) (s0 : -(15875 / 10000) ≤ D * q ^ 2) (s1 : D * q ^ 2 ≤ 31186 / 10000) :
    let c := cbF fma a
    let b := trB fma c d
    (Fin64 c ∧ |val c - √q| ≤ 19 / 10 ^ 12 * √q) ∧ ∃ i : ℕ, i < 3 ∧ ixW b = BitVec.ofNat 32 i ∧
      (Fin64 (frF b + frF b) ∧ |val (frF b + frF b)| ≤ 1 ∧ |val (frF b + frF b) - (200 / 157 * (D * q ^ 2 + 27 / 17) - (2 * i + 1))| ≤ 4 / 10 ^ 10) ∧
      Fin64 (maM .nearest fma (c * c) (f64w 0x401a666666666666) (f64w 0xbff0000000000000)) ∧
      |val (maM .nearest fma (c * c) (f64w 0x401a666666666666) (f64w 0xbff0000000000000))| ≤ 1 ∧
      |val (maM .nearest fma (c * c) (f64w 0x401a666666666666) (f64w 0xbff0000000000000)) - (33 / 5 * q - 1)| ≤ 4 / 10 ^ 10 := by
  intro c b
  obtain ⟨fc, hc⟩ := cb_ok4 fma fa (by linarith only [a6]) (a24.trans (by norm_num)) hq h3
  refine ⟨⟨fc, hc⟩, ?_⟩
  obtain ⟨⟨f1, e1⟩, ⟨f2, e2⟩, ⟨f3, e3⟩, f4, e4⟩ := wK
  have v0 := Real.sqrt_pos.2 hq
  have vv := Real.mul_self_sqrt hq.le
  have rc : Re (val c) (√q) (19 / 10 ^ 12) := by rw [Re, abs_of_pos v0]; exact hc
  obtain ⟨fq, rq⟩ := mul_re fc fc rc rc (by norm_num) (by norm_num) (by rw [vv, abs_of_pos hq]; exact le_trans (by norm_num) q2)
    (by rw [vv, abs_of_pos hq]; exact q1.trans (by norm_num))
  rw [vv] at rq
  replace rq := rq.mono (f := 39 / 10 ^ 12) (by norm_num)
  have rq' := rq
  rw [Re, abs_of_pos hq] at rq'
  -- `d·c²`
  have S1 : |D * q ^ 2| ≤ 32 / 10 := by rw [abs_le]; constructor <;> linarith only [s0, s1]
  have hP : Fin64 (d * (c * c)) ∧ Re (val (d * (c * c))) (D * q) (40 / 10 ^ 12) := by
    rcases hS with rfl | hS
    · have z : val d = 0 := by simpa [Re] using hd
      obtain ⟨g, v⟩ := mul_ok fd fq (by rw [z]; norm_num)
      have : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid ⟨0, 0, by simp, by norm_num, by norm_num⟩
      exact ⟨g, by rw [v, z, Re]; simp [this]⟩
    · obtain ⟨g, r⟩ := mul_re fd fq hd rq (by positivity) (by norm_num) (by
        rw [abs_mul, abs_of_pos hq]
        exact le_trans (by norm_num) (mul_le_mul hS q2 (by positivity) (abs_nonneg _))) (by
        have : |D * q| = |D * q ^ 2| / q := by rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos (by positivity : 0 < q ^ 2)]; field_simp
        rw [this, div_le_iff₀ hq]
        refine S1.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left q2 (by positivity))))
      exact ⟨g, r.mono (by norm_num)⟩
  obtain ⟨fp, rp⟩ := hP
  have rk : Re (val (f64w 0x3fe461d59ae78a99)) (100 / 157) (1 / 10 ^ 15) := by
    rw [Re, abs_of_pos (by norm_num : (0 : ℝ) < 100 / 157)]; exact e1.trans (by norm_num)
  obtain ⟨fk, rk⟩ := mul_re fq f1 rq rk (by norm_num) (by norm_num)
    (by rw [abs_of_pos (by positivity)]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right q2 (by norm_num)))
    (by rw [abs_of_pos (by positivity)]; exact (mul_le_mul_of_nonneg_right q1 (by norm_num)).trans (by norm_num))
  replace rk := rk.mono (f := 40 / 10 ^ 12) (by norm_num)
  have pr := rp.mul rk (by norm_num)
  replace pr := pr.mono (f := 81 / 10 ^ 12) (by norm_num)
  rw [Re, show D * q * (q * (100 / 157)) = 100 / 157 * (D * q ^ 2) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100 / 157)] at pr
  obtain ⟨s2, s3⟩ := abs_le.1 S1
  obtain ⟨p1, p2⟩ := abs_le.1 pr
  obtain ⟨k1, k2⟩ := abs_le.1 e2
  obtain ⟨fb, eb⟩ := ma_ok fma fp fk f2 (M := 4) (by
    have a1 : |val (d * (c * c)) * val (c * c * f64w 0x3fe461d59ae78a99)| ≤ 3 := by
      rw [abs_le]; norm_num [-abs_mul] at p1 p2 ⊢; constructor <;> linarith only [p1, p2, S1, s2, s3]
    have a2 : |val (f64w 0x3fe05f26142472b7)| ≤ 1 := by rw [abs_le]; norm_num at k1 k2 ⊢; constructor <;> linarith only [k1, k2]
    linarith only [a1, a2]) (by norm_num)
  change Fin64 b at fb
  change |val b - _| ≤ _ at eb
  have eb' : |val b - (100 / 157 * (D * q ^ 2 + 27 / 17) - 1 / 2)| ≤ 18 / 10 ^ 11 := by
    rw [abs_le] at eb ⊢
    norm_num [-abs_mul] at eb p1 p2 k1 k2 ⊢
    constructor <;> linarith only [eb.1, eb.2, p1, p2, k1, k2, S1]
  obtain ⟨b1, b2⟩ := abs_le.1 eb'
  obtain ⟨i, hi, w, ff, vf, hf⟩ := fr_ok (K := 3) (by norm_num) fb (by norm_num at b1 ⊢; linarith only [b1, s0])
    (by norm_num at b2 ⊢; linarith only [b2, s1])
  obtain ⟨g1, g2, g3⟩ := dbl_ok ff hf
  obtain ⟨u1, u2⟩ := abs_le.1 rq'
  obtain ⟨w1, w2⟩ := abs_le.1 e3
  have eu : |val (c * c) * val (f64w 0x401a666666666666) - 33 / 5 * q| ≤ 8 / 10 ^ 11 := by
    have r3 : Re (val (f64w 0x401a666666666666)) (33 / 5) (1 / 10 ^ 15) := by
      rw [Re, abs_of_pos (by norm_num : (0 : ℝ) < 33 / 5)]; exact e3.trans (by norm_num)
    have := rq.mul r3 (by norm_num)
    rw [Re, abs_of_pos (by positivity : 0 < q * (33 / 5))] at this
    rw [show 33 / 5 * q = q * (33 / 5) by ring]
    refine this.trans ?_
    norm_num; linarith only [q1]
  obtain ⟨z1, z2⟩ := abs_le.1 eu
  obtain ⟨fu, ev⟩ := ma_ok fma fq f3 f4 (M := 4) (by
    rw [e4, abs_neg, abs_one]
    have : |val (c * c) * val (f64w 0x401a666666666666)| ≤ 3 := by rw [abs_le]; norm_num at z1 z2 ⊢; constructor <;> linarith only [z1, z2, q1, hq]
    linarith only [this]) (by norm_num)
  rw [e4] at ev
  refine ⟨i, hi, w, ⟨g1, g2, ?_⟩, fu, ?_, ?_⟩
  · rw [vf] at g3
    rw [abs_le] at g3 ⊢
    norm_num at g3 b1 b2 ⊢
    constructor <;> linarith only [g3.1, g3.2, b1, b2]
  · rw [abs_le] at ev ⊢
    norm_num at ev z1 z2 q2 ⊢
    constructor <;> linarith only [ev.1, ev.2, z1, z2, q1, q2]
  · rw [abs_le] at ev ⊢
    norm_num at ev z1 z2 ⊢
    constructor <;> linarith only [ev.1, ev.2, z1, z2]

/-- **`trV`.** -/
theorem trV_ok (fma : Bool) {a d : Binary64} (fa : Fin64 a) (fd : Fin64 d) (a6 : 6 ≤ val a) (a24 : val a ≤ 2 ^ 24) {q D : ℝ}
    (hq : 0 < q) (h3 : q ^ 3 * val a ^ 2 = 1) (q1 : q ≤ 303 / 1000) (q2 : 1 / 2 ^ 16 ≤ q) (hd : Re (val d) D (1 / 2 ^ 51))
    (hS : D = 0 ∨ 1 / 2 ^ 60 ≤ |D|) (s0 : -(15875 / 10000) ≤ D * q ^ 2) (s1 : D * q ^ 2 ≤ 31186 / 10000) :
    ∃ i : ℕ, i < 3 ∧ |200 / 157 * (D * q ^ 2 + 27 / 17) - (2 * i + 1)| ≤ 1 + 1 / 2 ^ 20 ∧
      (Fin64 (trV fma false a d) ∧
        |val (trV fma false a d) - √q * (ev2 (200 / 157 * (D * q ^ 2 + 27 / 17) - (2 * i + 1)) (33 / 5 * q - 1) (nTJ i) / 2 ^ 120)| ≤ 5 / 10 ^ 10 * √q ∧ |val (trV fma false a d)| ≤ 3 * √q) ∧
      (Fin64 (trV fma true a d) ∧
        |val (trV fma true a d) - √q * (ev2 (200 / 157 * (D * q ^ 2 + 27 / 17) - (2 * i + 1)) (33 / 5 * q - 1) (nTY i) / 2 ^ 120)| ≤ 14 / 10 ^ 10 * √q ∧ |val (trV fma true a d)| ≤ 7 * √q) := by
  obtain ⟨⟨fc, hc⟩, i, hi, w, ⟨ft, t1, et⟩, fu, u1, eu⟩ := args fma fa fd a6 a24 hq h3 q1 q2 hd hS s0 s1
  refine ⟨i, hi, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (200 / 157 * (D * q ^ 2 + 27 / 17) - (2 * (i : ℝ) + 1)) (val (frF (trB fma (cbF fma a) d) + frF (trB fma (cbF fma a) d)))
    rw [abs_sub_comm (_ - _) (val _)] at this
    norm_num at et ⊢; linarith only [this, et, t1]
  unfold trV
  simp only [w, Bool.false_eq_true, ite_false, ite_true]
  have v0 := Real.sqrt_pos.2 hq
  have v1 : √q ≤ 6 / 10 := by rw [Real.sqrt_le_left (by norm_num)]; exact q1.trans (by norm_num)
  have v2 : 1 / 2 ^ 8 ≤ √q := by rw [Real.le_sqrt' (by positivity)]; exact le_trans (by norm_num) q2
  generalize cbF fma a = c at *
  generalize frF _ + frF _ = t at *
  generalize maM .nearest fma (c * c) _ _ = u at *
  generalize 200 / 157 * (D * q ^ 2 + 27 / 17) - (2 * (i : ℝ) + 1) = T at *
  generalize 33 / 5 * q - 1 = U at *
  have fin : ∀ {P : Binary64} {E : ℝ} {b l e : ℝ}, Fin64 P → |val P| ≤ b + 1 / 1000 → 0 ≤ b → b ≤ 3 → |val P - E| ≤ 67 / 2 ^ 53 * b + 1001 / 1000 * (4 / 10 ^ 10) * l →
      67 / 2 ^ 53 * b + 1001 / 1000 * (4 / 10 ^ 10) * l + 2 / 10 ^ 11 * (b + 1 / 1000) ≤ e → Fin64 (c * P) ∧ |val (c * P) - √q * E| ≤ e * √q ∧ |val (c * P)| ≤ (2 * b + 1) * √q := by
    intro P E b l e fP hP b0 b3 hE he
    have c1 : |val c| ≤ 61 / 100 := by
      have := abs_sub_abs_le_abs_sub (val c) (√q)
      rw [abs_of_pos v0] at this; norm_num at hc; linarith only [this, hc, v1]
    have pm := mul_le_mul c1 hP (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at pm
    obtain ⟨g, v⟩ := mul_ok fc fP (by norm_num [-abs_mul]; linarith only [pm, b3])
    refine ⟨g, ?_⟩
    have r := rn_err (val c * val P)
    have m1 := mul_le_mul hc hP (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_left hE v0.le
    rw [← abs_mul] at m1
    rw [← abs_of_pos v0, ← abs_mul, abs_of_pos v0] at m2
    have t1 := abs_sub_le (Model.roundAt fmt (val c * val P)) (val c * val P) (√q * E)
    have t2 : |val c * val P - √q * E| ≤ |(val c - √q) * val P| + |√q * (val P - E)| := by
      rw [show val c * val P - √q * E = (val c - √q) * val P + √q * (val P - E) by ring]; exact abs_add_le _ _
    have cc : |val c * val P| ≤ 2 * √q * (b + 1 / 1000) := by
      have := abs_sub_abs_le_abs_sub (val c) (√q)
      rw [abs_of_pos v0] at this
      rw [abs_mul]; exact mul_le_mul (by norm_num at hc; linarith only [this, hc, v0]) hP (abs_nonneg _) (by positivity)
    have k := mul_le_mul_of_nonneg_right he v0.le
    have k2 := mul_nonneg v0.le b0
    rw [v]
    constructor
    · norm_num [-abs_mul] at r m1 m2 k v2 ⊢
      linarith only [r, m1, m2, t1, t2, cc, k, k2, v2]
    · have t3 := abs_sub_abs_le_abs_sub (Model.roundAt fmt (val c * val P)) (val c * val P)
      have k3 := mul_le_mul_of_nonneg_left b3 v0.le
      norm_num [-abs_mul] at r v2 ⊢
      linarith only [r, t3, cc, k2, k3, v2]
  have sz : ∀ {P : Binary64} {E b : ℝ}, |E| ≤ b → |val P - E| ≤ 67 / 2 ^ 53 * b → 0 ≤ b → b ≤ 3 → |val P| ≤ b + 1 / 1000 := fun {P E b} h1 h2 b0 b3 => by
    have := abs_sub_abs_le_abs_sub (val P) E
    norm_num at h2; linarith only [this, h1, h2, b3]
  constructor
  · obtain ⟨k1, k2⟩ := tjOK hi
    have hr : ((BitVec.ofNat 32 i <<< 7) + 384#32).toNat = 384 + 128 * i := by interval_cases i <;> rfl
    obtain ⟨fP, eP⟩ := cxF_ok fma (kt := 4) (by norm_num) (by norm_num) (by decide) k1 (by norm_num) (by norm_num) hr (r' := 0#32) rfl ft t1 fu u1
    obtain ⟨-, eQ⟩ := cxF_at fma (kt := 4) (by norm_num) (by norm_num) (by decide) k1 (by norm_num) (by norm_num) k2 hr (r' := 0#32) rfl ft t1 fu u1 et eu (by norm_num)
    have : nTJ i = cwN spTJ Data.TT (384 + 128 * i) ++ cwN [] Data.TT 0 := (List.append_nil _).symm
    rw [this]
    refine (fun h => ⟨h.1, h.2.1, h.2.2.trans (by norm_num)⟩) (fin fP (sz (cx_le k1 t1 u1) eP (by norm_num) (by norm_num)) (by norm_num) (by norm_num) eQ (by norm_num))
  · obtain ⟨k1, k2⟩ := tyOK hi
    have hr : ((BitVec.ofNat 32 i <<< 7) + 0#32).toNat = 0 + 128 * i := by interval_cases i <;> rfl
    obtain ⟨fP, eP⟩ := cxF_ok fma (kt := 4) (by norm_num) (by norm_num) (by decide) k1 (by norm_num) (by norm_num) hr (r' := 0#32) rfl ft t1 fu u1
    obtain ⟨-, eQ⟩ := cxF_at fma (kt := 4) (by norm_num) (by norm_num) (by decide) k1 (by norm_num) (by norm_num) k2 hr (r' := 0#32) rfl ft t1 fu u1 et eu (by norm_num)
    have : nTY i = cwN spTY Data.TT (0 + 128 * i) ++ cwN [] Data.TT 0 := (List.append_nil _).symm
    rw [this]
    refine (fun h => ⟨h.1, h.2.1, h.2.2.trans (by norm_num)⟩) (fin fP (sz (cx_le k1 t1 u1) eP (by norm_num) (by norm_num)) (by norm_num) (by norm_num) eQ (by norm_num))

end Mathri.Special.BesselJV.F32
