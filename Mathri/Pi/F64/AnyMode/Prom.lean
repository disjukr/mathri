/-
The promises of binary64 `sinpi`, `cospi` and `tanpi` for the programs of every rounding mode:
a `_pN` outside round-to-nearest on `|x| < 2^27` (`Mathri.AltMode64`), and `_cr` rounded in the
mode or NaN (`Mathri.AltDir64`).
-/
module

public import Mathri.Pi.F64.AnyMode.Spec
public import Mathri.Promise.Alt64
import Mathri.F64.Directed
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## `_pN` -/

private theorem pi_key {f g : Fn1D} {F : Mode → Binary64 → Binary64} {m : Mode} (hm : m.InC)
    (hg : ∀ x, g.runM m x = F m x) (x : Binary64) :
    f.runAlt64 g wAnPiHi m x = f.run x ∨
      (alt64Cond wAnPiHi x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧
        f.runAlt64 g wAnPiHi m x = F m x) := by
  unfold Fn1D.runAlt64
  split_ifs with h
  · exact .inr ⟨h.2, hm.resolve_left h.1, hg x⟩
  · exact .inl rfl

private theorem pi_acc {p : ℤ} (hp : 0 ≤ p) {y : Binary64} {v : ℝ}
    (h : Fin64 y ∧ |val y - v| ≤ ulp v) : Acc64 (some p) y v := by
  refine ⟨h.1, h.2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
  exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)

/-- A program of `sinpi` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as
`sinpiAnyFn`. -/
theorem sinpi_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : SinPiSpec64 f.run (some p))
    {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (name : String) (m : Mode) (hm : m.InC) :
    SinPiSpec64 (f.runAlt64 (sinpiAnyFn T.ws name) wAnPiHi m) (some p) := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key := pi_key (f := f) (g := sinpiAnyFn T.ws name) (F := sinpiAnyF T.ws) hm
    (sinpiAnyFn_runM T.ws name m)
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx hn
    · exact pi_acc hp ((sinpiAnyF_spec hok hcr hd hc).1 hn)
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h2 x hx n hn
    · exact (sinpiAnyF_spec hok hcr hd hc).2 n hn
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h3 x hx
    · exact absurd (piHi_cond hc).1 hx

/-- A program of `cospi` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as
`cospiAnyFn`. -/
theorem cospi_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : CosPiSpec64 f.run (some p))
    {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (name : String) (m : Mode) (hm : m.InC) :
    CosPiSpec64 (f.runAlt64 (cospiAnyFn T.ws name) wAnPiHi m) (some p) := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key := pi_key (f := f) (g := cospiAnyFn T.ws name) (F := cospiAnyF T.ws) hm
    (cospiAnyFn_runM T.ws name m)
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx hn
    · exact pi_acc hp ((cospiAnyF_spec hok hcr hd hc).1 hn)
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h2 x hx n hn
    · exact (cospiAnyF_spec hok hcr hd hc).2 n hn
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h3 x hx
    · exact absurd (piHi_cond hc).1 hx

/-- A program of `tanpi` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as
`tanpiAnyFn`. -/
theorem tanpi_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : TanPiSpec64 f.run (some p))
    {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (name : String) (m : Mode) (hm : m.InC) :
    TanPiSpec64 (f.runAlt64 (tanpiAnyFn T.ws name) wAnPiHi m) (some p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have key := pi_key (f := f) (g := tanpiAnyFn T.ws name) (F := tanpiAnyF T.ws) hm
    (tanpiAnyFn_runM T.ws name m)
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx hn
    · exact pi_acc hp ((tanpiAnyF_spec hok hcr hd hc).1 hn)
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h2 x hx n hn
    · exact (tanpiAnyF_spec hok hcr hd hc).2.1 n hn
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h3 x hx n hn
    · exact (tanpiAnyF_spec hok hcr hd hc).2.2 n hn
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h4 x hx
    · exact absurd (piHi_cond hc).1 hx

/-! ## `_cr` -/

private theorem pi_wE : (Fin64 (ExecFloat.Binary.ofNatBits wAnE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAnE : Binary64) = 384 / 2 ^ 69) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wTanE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wTanE : Binary64) = 768 / 2 ^ 69) := by
  refine ⟨?_, ?_⟩
  · have := of_decodes (w := wAnE) (q := 384 / 2 ^ 69) (by decide +kernel)
    push_cast at this; exact this
  · have := of_decodes (w := wTanE) (q := 768 / 2 ^ 69) (by decide +kernel)
    push_cast at this; exact this

/-- `zivDD` of a row near `v`. -/
private theorem pi_ziv (m : Mode) {h l : Binary64} {v : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (e1 : |val h + val l - v| ≤ 336 / 2 ^ 69 * |v|) (e2 : |val l| ≤ 1 / 4000 * |v|)
    (y1 : 1 / 2 ^ 70 ≤ |v|) (y2 : |v| ≤ 1) :
    zivDD m (ExecFloat.Binary.ofNatBits wAnE) h l =
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m v (zivDD m (ExecFloat.Binary.ofNatBits wAnE) h l) := by
  obtain ⟨⟨fE, vE⟩, -⟩ := pi_wE
  refine zivDD_spec m fh fl fE vE (by norm_num) (B := 336 / 2 ^ 69) (by norm_num) (by norm_num)
    e1 e2 ?_ ?_
  · refine le_trans ?_ y1
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · refine y2.trans ?_
    exact one_le_zpow₀ (by norm_num) (by norm_num)

private theorem pi_not_tiny {x : Binary64} (hx : Fin64 x) (h : ¬ alt64Cond wAnPiTiny x) :
    1 / 2 ^ 60 ≤ |val x| := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAnPiTiny.toNat = 963 * 2 ^ 52 from rfl] at h
  have hw := toNatBits_lt64 x
  have := (le_abs_of_word hx (T := 963) (by norm_num) (by omega)).1
  rwa [show (2 : ℝ) ^ (((963 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 60 by norm_num] at this

/-- **`sinpi` in any mode**, rounded in the mode or NaN, from `2^-60`. -/
theorem sinpiAnyCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64}
    (hl : ¬ alt64Cond wAnPiTiny x) (hc : alt64Cond wAnPiHi x) :
    sinpiAnyCR T.ws m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.sin (Real.pi * val x)) (sinpiAnyCR T.ws m x) := by
  obtain ⟨hx, hhi⟩ := piHi_cond hc
  obtain ⟨ex, val_⟩ := sinpi_near hok hcr m true hx (.inr (pi_not_tiny hx hl)) hhi
  unfold sinpiAnyCR
  split_ifs with h
  · exact .inl rfl
  · obtain ⟨f1, f2, e1, e2, low⟩ := val_ (fun n hn => h (ex.2 ⟨n, hn⟩))
    exact pi_ziv m f1 f2 e1 e2 low (Real.abs_sin_le_one _)

/-- **`tanpi` in any mode**, rounded in the mode or NaN, from `2^-60`. -/
theorem tanpiAnyCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64}
    (hl : ¬ alt64Cond wAnPiTiny x) (hc : alt64Cond wAnPiHi x) :
    tanpiAnyCR T.ws m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.tan (Real.pi * val x)) (tanpiAnyCR T.ws m x) := by
  obtain ⟨hx, hhi⟩ := piHi_cond hc
  obtain ⟨ex, -, val_⟩ := tanpi_near hok hcr m true hx (.inr (pi_not_tiny hx hl)) hhi
  unfold tanpiAnyCR
  split_ifs with h
  · exact .inl rfl
  obtain ⟨fq, ft, e1, e2, y1, y2⟩ := val_ (fun j hj => h (ex.2 ⟨j, by rw [← hj]; ring⟩)) (piQT T.ws m x) rfl
  obtain ⟨-, fE, vE⟩ := pi_wE
  refine zivDD_spec m fq ft fE vE (by norm_num) (B := 673 / 2 ^ 69) (by norm_num) (by norm_num) e1
    (e2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) ?_ ?_
  · refine le_trans ?_ y1
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · refine y2.trans ?_
    rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- A directed rounding of a `u` strictly between `1 - 2^-53` and `1`. -/
private theorem pi_round_one {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {u : ℝ}
    (h1 : 1 - 1 / 2 ^ 53 < u) (h2 : u < 1) :
    Model.roundAt fmt u m = if m = .up then 1 else 1 - 1 / 2 ^ 53 := by
  have gp : OnGrid (1 - 1 / 2 ^ 53) := by
    have := onGrid_of_int (2 ^ 53 - 1) (-53) (by norm_num) (by norm_num)
    rwa [show (((2 ^ 53 - 1 : ℤ)) : ℝ) * 2 ^ (-53 : ℤ) = 1 - 1 / 2 ^ 53 by norm_num] at this
  have g1 : OnGrid 1 := by
    have := onGrid_of_int 1 0 (by norm_num) (by norm_num)
    rwa [show ((1 : ℤ) : ℝ) * 2 ^ (0 : ℤ) = 1 by norm_num] at this
  obtain ⟨lo, hi⟩ := roundAtM_between m gp g1 h1.le h2.le
  -- no grid point strictly between
  have two : ∀ g : ℝ, OnGrid g → 1 - 1 / 2 ^ 53 ≤ g → g ≤ 1 → g = 1 - 1 / 2 ^ 53 ∨ g = 1 := by
    intro g gg a b
    obtain ⟨n, hn⟩ := exists_int_of_le gg (-1) (by
      rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num,
        abs_of_nonneg (le_trans (by norm_num) a)]
      exact le_trans (by norm_num) a)
    rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hn
    have n1 : (2 : ℝ) ^ 53 - 1 ≤ n := by linarith only [hn, a]
    have n2 : (n : ℝ) ≤ 2 ^ 53 := by linarith only [hn, b]
    have n1' : (2 : ℤ) ^ 53 - 1 ≤ n := by exact_mod_cast n1
    have n2' : n ≤ (2 : ℤ) ^ 53 := by exact_mod_cast n2
    rcases (show n = 2 ^ 53 - 1 ∨ n = 2 ^ 53 by omega) with e | e
    · left; rw [hn, e]; norm_num
    · right; rw [hn, e]; norm_num
  have g := two _ (onGrid_roundAtM m u) lo hi
  have down : Model.roundAt fmt u m ≤ u → Model.roundAt fmt u m = 1 - 1 / 2 ^ 53 := fun h =>
    g.resolve_right fun e => by linarith only [h, e, h2]
  rcases hm with rfl | rfl | rfl
  · rw [ite_eq_right (by decide)]
    exact down (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) u).2.1
  · rw [ite_eq_left rfl]
    have h : u ≤ Model.roundAt fmt u .up :=
      (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) u).2.1
    exact g.resolve_left fun e => by linarith only [h, e, h1]
  · rw [ite_eq_right (by decide)]
    exact down ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) u).1
      (le_trans (by norm_num) h1.le)).2.1

/-- **`cospi` in the directed modes**, rounded in the mode or NaN, off `±0`. -/
theorem cospiAnyCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hl : ¬ alt64Cond 1#64 x) (hc : alt64Cond wAnPiHi x) :
    cospiAnyCR T.ws m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.cos (Real.pi * val x)) (cospiAnyCR T.ws m x) := by
  obtain ⟨hx, hhi⟩ := piHi_cond hc
  have x0 : val x ≠ 0 := by
    intro h0
    apply hl
    unfold alt64Cond
    rw [word64_abs_toNat, an_word_of_val_zero hx h0]
    decide
  unfold cospiAnyCR
  by_cases h : alt64Cond wAnCosTiny x
  · right
    rw [ite_eq_left h]
    have hs := (piCos_cond hx).1 h
    have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
    have one : Fin64 (ExecFloat.Binary.ofNatBits wAnOne : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits wAnOne : Binary64) = 1 := by
      have := of_decodes (w := wAnOne) (q := 1) (by decide +kernel)
      push_cast at this; exact this
    have eps : Fin64 (ExecFloat.Binary.ofNatBits wAnEps : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits wAnEps : Binary64) = 1 / 2 ^ 60 := by
      have := of_decodes (w := wAnEps) (q := 1 / 2 ^ 60) (by decide +kernel)
      push_cast at this; exact this
    obtain ⟨f, v⟩ := subM_spec m one.1 eps.1 (by
      rw [one.2, eps.2, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 60)]
      exact le_trans (by norm_num) big)
    rw [one.2, eps.2] at v
    have hxa : |val x| < 1 / 2 ^ 30 := hs
    have hpi0 := Real.pi_pos
    have c1 : 1 - 1 / 2 ^ 53 < Real.cos (Real.pi * val x) := by
      have hy : |Real.pi * val x| ≤ 4 * (1 / 2 ^ 30) := by
        rw [abs_mul, abs_of_pos hpi0]
        exact mul_le_mul Real.pi_le_four hxa.le (abs_nonneg _) (by norm_num)
      have c := Real.one_sub_sq_div_two_le_cos (x := Real.pi * val x)
      have c2 : (Real.pi * val x) ^ 2 ≤ (4 * (1 / 2 ^ 30)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      linarith only [c, c2]
    have c2 : Real.cos (Real.pi * val x) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) fun e => ?_
      have h2 : |Real.pi * val x| < 2 * Real.pi := by
        rw [abs_mul, abs_of_pos hpi0, mul_comm 2]
        exact mul_lt_mul_of_pos_left (hxa.trans (by norm_num)) hpi0
      have := (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.1 h2).1 (abs_lt.1 h2).2).1 e
      rcases mul_eq_zero.1 this with h3 | h3
      · exact hpi0.ne' h3
      · exact x0 h3
    have r1 := pi_round_one hm (u := 1 - 1 / 2 ^ 60) (by norm_num) (by norm_num)
    have r2 := pi_round_one hm c1 c2
    have e : Model.roundAt fmt (1 - 1 / 2 ^ 60) m =
        Model.roundAt fmt (Real.cos (Real.pi * val x)) m := r1.trans r2.symm
    refine isRound_mid f (v.trans e) ?_ ?_
    · rw [abs_of_nonneg (le_trans (by norm_num) c1.le)]
      refine le_trans ?_ c1.le
      rw [show (2 : ℝ) ^ (-900 : ℤ) = (2 ^ 900)⁻¹ by rw [zpow_neg]; rfl]
      exact le_trans (inv_anti₀ (by norm_num : (0 : ℝ) < 2)
        (le_self_pow₀ (by norm_num) (by norm_num))) (by norm_num)
    · exact (Real.abs_cos_le_one _).trans (one_le_zpow₀ (by norm_num) (by norm_num))
  · rw [ite_eq_right h]
    have hlo : 1 / 2 ^ 60 ≤ |val x| := le_trans (by norm_num) ((piCos_cond hx).2 h)
    obtain ⟨ex, val_⟩ := cospi_near hok hcr m true hx (.inr hlo) hhi
    split_ifs with h'
    · exact .inl rfl
    · obtain ⟨f1, f2, e1, e2, low⟩ := val_ (fun n hn => h' (ex.2 ⟨n, hn⟩))
      exact pi_ziv m f1 f2 e1 e2 low (Real.abs_cos_le_one _)

end Mathri.Pi
