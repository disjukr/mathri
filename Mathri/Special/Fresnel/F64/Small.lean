/-
The binary64 Fresnel integrals for `a < 1/2`: `S` as `q/2 + t`, `q` the rounded cube, and `C` as `a - a·u`
(`smS_spec`, `smC_spec`).
-/
module

public import Mathri.Special.Fresnel.F64.Kit
public import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.Fresnel FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Finset

set_option exponentiation.threshold 2000

theorem half_word : Fin64 (d64 wH.toNat) ∧ val (d64 wH.toNat) = 1 / 2 := by
  have h := of_decodes (w := wH.toNat) (q := 1 / 2) (by decide +kernel)
  push_cast at h; exact h

theorem half_word' : val (SL.word 0x3fe0000000000000) = 1 / 2 := half_word.2

/-! ## The ideals -/

private theorem idS (a : Binary64) (A : ℝ) :
    (SL.irun smallSOps [a] [A]).getD 12 0 = val (a * a * a) ∧
      (SL.irun smallSOps [a] [A]).getD 0 0 = val (a * a * a) * evw sSW (val (a * a) ^ 2) + (A ^ 3 - val (a * a * a)) / 2 := by
  constructor
  · simp only [smallSOps, SL.irun, SL.Op.ideal, SL.Op.eval, SL.Arg.ideal, SL.Arg.get, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append]
  · simp only [smallSOps, sSW, SL.irun, SL.Op.ideal, SL.Op.eval, SL.Arg.ideal, SL.Arg.get, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append, evw, half_word']
    ring

private theorem idSN (a : Binary64) (A : ℝ) :
    (SL.irun smallSOpsN [a] [A]).getD 19 0 = val (a * a * a) ∧
      (SL.irun smallSOpsN [a] [A]).getD 0 0 = val (a * a * a) * evw sSW (val (a * a) ^ 2) + (A ^ 3 - val (a * a * a)) / 2 := by
  constructor
  · simp only [smallSOpsN, SL.irun, SL.Op.ideal, SL.Op.eval, SL.Arg.ideal, SL.Arg.get, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append]
  · simp only [smallSOpsN, sSW, SL.irun, SL.Op.ideal, SL.Op.eval, SL.Arg.ideal, SL.Arg.get, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append, evw, half_word']
    ring

theorem idT (a : Binary64) (A : ℝ) :
    ((SL.irun tinySOps [a] [A]).getD 4 0 = val (a * a * a) ∧ (SL.irun tinySOps [a] [A]).getD 0 0 =
        val (a * a * a) * val (SL.word 0x3f982a4705ae6cb1) + (A ^ 3 - val (a * a * a)) / 2) ∧
      (SL.irun tinySOpsN [a] [A]).getD 6 0 = val (a * a * a) ∧ (SL.irun tinySOpsN [a] [A]).getD 0 0 =
        val (a * a * a) * val (SL.word 0x3f982a4705ae6cb1) + (A ^ 3 - val (a * a * a)) / 2 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
  simp only [tinySOps, tinySOpsN, SL.irun, SL.Op.ideal, SL.Op.eval, SL.Arg.ideal, SL.Arg.get, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append, half_word'] <;> ring

private theorem idC (a : Binary64) (A : ℝ) :
    (SL.irun smallCOps [a] [A]).getD 0 0 = A ^ 4 * evw sCW (A ^ 4) ∧ (SL.irun smallCOpsN [a] [A]).getD 0 0 = A ^ 4 * evw sCW (A ^ 4) := by
  constructor <;>
  simp only [smallCOps, smallCOpsN, sCW, SL.irun, SL.Op.ideal, SL.Arg.ideal, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append, evw] <;> ring

/-! ## The runs -/

def smAV : SL.AV := ⟨2 ^ 256, 2 ^ 256, 0, 1, 93⟩
def smAC : SL.AV := ⟨2 ^ 256, 2 ^ 256, 0, 1, 1074⟩
def tiAV : SL.AV := ⟨2 ^ 257, 2 ^ 256, 0, 0, 52⟩

private theorem run_s : erOK ⟨2 ^ 255, 40⟩ smallSOps [smAV] 12 3 0 = true ∧ erOK ⟨2 ^ 255, 40⟩ smallSOpsN [smAV] 19 3 0 = true ∧
    erOK ⟨2 ^ 255, 40⟩ smallSOps [smAV] 0 3 (31 * 2 ^ 195) = true ∧ erOK ⟨2 ^ 255, 40⟩ smallSOpsN [smAV] 0 3 (31 * 2 ^ 195) = true := by decide +kernel

private theorem run_c : erOK ⟨2 ^ 255, 31⟩ smallCOps [smAC] 0 4 (2 ^ 204) = true ∧
    erOK ⟨2 ^ 255, 31⟩ smallCOpsN [smAC] 0 4 (2 ^ 204) = true := by decide +kernel

theorem run_t : erOK oneCfg tinySOps [tiAV] 4 0 0 = true ∧ erOK oneCfg tinySOpsN [tiAV] 6 0 0 = true ∧
    erOK oneCfg tinySOps [tiAV] 0 0 (1025 * 2 ^ 191) = true ∧ erOK oneCfg tinySOpsN [tiAV] 0 0 (1025 * 2 ^ 191) = true := by decide +kernel

/-! ## The polynomials -/

/-- `S(x)/x³ - 1/2`, `(1 - C(x)/x)/x⁴`. -/
def cS' (k : ℕ) : ℚ := if k = 0 then cS 0 - 1 / 2 else cS k
def cC' (k : ℕ) : ℚ := -cC (k + 1)

private theorem pol_s : polyPos 100 cS' 11 sSW 40 (2 ^ 35 + 1) (2 ^ 41) = true := by decide +kernel
private theorem pol_c : polyPos 100 cC' 10 sCW 40 (2 ^ 35 + 1) (2 ^ 44) = true := by decide +kernel
theorem lip_s : ∑ j ∈ range 11, |cS' j| * (j * (1 / 15) ^ (j - 1)) ≤ 1 / 10 := by decide +kernel
private theorem bd_s : ∑ j ∈ range 11, |cS' j| * (1 / 16) ^ j ≤ 3 / 100 := by decide +kernel

theorem ser_s (w : ℝ) : ∑ k ∈ range 11, (cS k : ℝ) * w ^ k = 1 / 2 + ∑ k ∈ range 11, (cS' k : ℝ) * w ^ k := by
  rw [sum_range_succ' _ 10, sum_range_succ' (fun k => (cS' k : ℝ) * w ^ k) 10]
  have e : ∀ k : ℕ, cS' (k + 1) = cS (k + 1) := fun k => ite_eq_right (Nat.succ_ne_zero k)
  simp only [e]
  have e0 : ((cS' 0 : ℚ) : ℝ) = cS 0 - 1 / 2 := by unfold cS'; push_cast; rfl
  rw [e0]; ring

private theorem ser_c (w : ℝ) : ∑ k ∈ range 11, (cC k : ℝ) * w ^ k = 1 - w * ∑ k ∈ range 10, (cC' k : ℝ) * w ^ k := by
  rw [sum_range_succ', mul_sum]
  have e0 : ((cC 0 : ℚ) : ℝ) = 1 := by unfold cC; norm_num
  rw [e0, pow_zero, mul_one, add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  unfold cC'; push_cast; ring

/-- The polynomial part of `S` below `3/100`. -/
private theorem sm_bd {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 16) : |∑ k ∈ range 11, (cS' k : ℝ) * w ^ k| ≤ 3 / 100 := by
  have h : ∑ j ∈ range 11, |(cS' j : ℝ)| * (1 / 16 : ℝ) ^ j ≤ 3 / 100 := by
    have := (Rat.cast_le (K := ℝ)).2 bd_s
    push_cast at this; exact this
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun j _ => ?_) h)
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 j)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 j) (abs_nonneg _)

/-! ## The rounded square and cube -/

theorem sq_cube {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 40 ≤ val a) (h1 : val a ≤ 2) :
    (|val (a * a) - val a ^ 2| ≤ val a ^ 2 * (101 / 100 / 2 ^ 53)) ∧
      Fin64 (a * a * a) ∧ |val (a * a * a) - val a ^ 3| ≤ val a ^ 3 * (203 / 100 / 2 ^ 53) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have a2 : (1 / 2 ^ 40 : ℝ) ^ 2 ≤ val a ^ 2 := pow_le_pow_left₀ (by positivity) h0 2
  have a3 : (1 / 2 ^ 40 : ℝ) ^ 3 ≤ val a ^ 3 := pow_le_pow_left₀ (by positivity) h0 3
  have b2 : val a ^ 2 ≤ 4 := (pow_le_pow_left₀ a0.le h1 2).trans (by norm_num)
  have e2 : val a * val a = val a ^ 2 := by ring
  obtain ⟨f1, v1⟩ := mul_ok fa fa (by rw [e2, abs_of_nonneg (sq_nonneg _)]; exact b2.trans (by norm_num))
  have r1 := rn_err (val a * val a)
  rw [← v1, e2, abs_of_nonneg (sq_nonneg (val a))] at r1
  have r1' : |val (a * a) - val a ^ 2| ≤ val a ^ 2 * (101 / 100 / 2 ^ 53) := by
    refine r1.trans ?_
    norm_num at a2 ⊢; linarith only [a2]
  have e3 : |val (a * a) * val a - val a ^ 3| ≤ val a ^ 3 * (101 / 100 / 2 ^ 53) := by
    rw [show val (a * a) * val a - val a ^ 3 = (val (a * a) - val a ^ 2) * val a by ring, abs_mul, abs_of_pos a0]
    exact (mul_le_mul_of_nonneg_right r1' a0.le).trans (le_of_eq (by ring))
  have p3 : 0 < val a ^ 3 := by positivity
  have b3 : val a ^ 3 ≤ 8 := (pow_le_pow_left₀ a0.le h1 3).trans (by norm_num)
  have m3 : |val (a * a) * val a| ≤ val a ^ 3 * (1 + 1 / 2 ^ 50) := by
    have := abs_add_le (val (a * a) * val a - val a ^ 3) (val a ^ 3)
    rw [sub_add_cancel, abs_of_pos p3] at this
    norm_num at this e3 ⊢; linarith only [this, e3, p3]
  obtain ⟨f2, v2⟩ := mul_ok f1 fa (m3.trans (by norm_num; linarith only [b3]))
  have r2 := rn_err (val (a * a) * val a)
  rw [← v2] at r2
  refine ⟨r1', f2, ?_⟩
  rw [show val (a * a * a) - val a ^ 3 = (val (a * a * a) - val (a * a) * val a) + (val (a * a) * val a - val a ^ 3) by ring]
  refine (abs_add_le _ _).trans ((add_le_add r2 e3).trans ?_)
  norm_num at a3 m3 ⊢; linarith only [a3, m3]

/-! ## `a < 1/2` -/

/-- The value of `q/2 + t`. -/
theorem half_spec (b : Bool) {q t : Binary64} (fq : Fin64 q) (ft : Fin64 t) (h0 : 1 / 2 ^ 200 ≤ |val q|) (h1 : |val q| ≤ 9) (h2 : |val t| ≤ 11) :
    Fin64 (halfF b q t) ∧ val (halfF b q t) = Model.roundAt fmt (val q / 2 + val t) := by
  obtain ⟨f5, v5⟩ := half_word
  have e : val q * (1 / 2) = val q / 2 := by ring
  have s : |val q / 2 + val t| ≤ 2 ^ 64 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num; linarith only [h1, h2]
  cases b
  · obtain ⟨f1, v1⟩ := mul_ok fq f5 (by rw [v5, e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num; linarith only [h1])
    rw [v5, e, roundAt_of_onGrid (onGrid_half (onGrid_val fq) (le_trans (by norm_num) h0))] at v1
    obtain ⟨f2, v2⟩ := add_ok f1 ft (by rw [v1]; exact s)
    rw [v1] at v2
    exact ⟨f2, v2⟩
  · have f : Fin64 (ExecFloat.Binary.fma q (d64 wH.toNat) t) := fma_fin fq f5 ft (by rw [v5, e]; exact big64 s)
    refine ⟨f, ?_⟩
    show val (ExecFloat.Binary.fma q (d64 wH.toNat) t) = _
    rw [fma_val f, v5, e]

theorem smCfg {k : ℕ} {ρ : ℝ} (h0 : 1 / 2 ^ k ≤ ρ) (h1 : ρ ≤ 1 / 2) : SL.Cfg.Ok ⟨2 ^ 255, k⟩ ρ := by
  have p : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨le_trans (by positivity) h0, h1.trans (by norm_num), ?_, .inr ?_⟩
  · rw [SL.S_eq]; push_cast
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq (by norm_num))
  · rwa [div_le_iff₀ p] at h0

/-- `q` and `t`. -/
private theorem qt_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 40 ≤ val a) (h1 : val a ≤ 1 / 2) :
    ∃ q t : Binary64, smF b false a = halfF b q t ∧ Fin64 q ∧ Fin64 t ∧ val q = val (a * a * a) ∧
      |val t - (val (a * a * a) * evw sSW (val (a * a) ^ 2) + (val a ^ 3 - val (a * a * a)) / 2)| ≤ 31 / 2 ^ 61 * val a ^ 3 := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have g : SL.Goods (val a) [smAV] [a] [val a] := by
    refine ⟨⟨fa, ?_, ?_, ?_, fun _ => ?_⟩, trivial⟩
    · rw [SL.S_eq, abs_of_pos a0, show smAV.m = 2 ^ 256 from rfl, show smAV.p = 1 from rfl, pow_one, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    · rw [SL.S_eq, abs_of_pos a0, show smAV.l = 2 ^ 256 from rfl, show smAV.p = 1 from rfl, pow_one, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    · rw [sub_self, abs_zero, zero_mul]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg a0.le _)
    · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fa) (-40) (by rw [abs_of_pos a0]; exact le_trans (by norm_num) h0)
      refine ⟨2 * n, ?_⟩
      rw [hn, show smAV.g = 93 from rfl, mul_assoc, show (2 : ℝ) ^ (-40 - 52 : ℤ) * 2 ^ 93 = 2 by norm_num]; push_cast; ring
  have ok := smCfg h0 h1
  cases b
  · obtain ⟨f1, v1⟩ := ex_spec ok run_s.2.1 g
    obtain ⟨f2, v2⟩ := er_spec ok run_s.2.2.2 g
    rw [(idSN a (val a)).1] at v1
    rw [(idSN a (val a)).2] at v2
    refine ⟨out smallSOpsN [a] 19, out smallSOpsN [a] 0, ?_, f1, f2, v1, v2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    · simp only [smF, Bool.false_eq_true, ite_false]
    · push_cast; norm_num
  · obtain ⟨f1, v1⟩ := ex_spec ok run_s.1 g
    obtain ⟨f2, v2⟩ := er_spec ok run_s.2.2.1 g
    rw [(idS a (val a)).1] at v1
    rw [(idS a (val a)).2] at v2
    refine ⟨out smallSOps [a] 12, out smallSOps [a] 0, ?_, f1, f2, v1, v2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    · simp only [smF, Bool.false_eq_true, ite_false, ite_true]
    · push_cast; norm_num

/-- **`S(a)`** for `2^-40 ≤ a ≤ 1/2`. -/
theorem smS_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 40 ≤ val a) (h1 : val a ≤ 1 / 2) :
    Fin64 (smF b false a) ∧ |val (smF b false a) - fresnelS (val a)| ≤ ulp (fresnelS (val a)) := by
  obtain ⟨q, t, e, fq, ft, vq, vt⟩ := qt_spec b fa h0 h1
  obtain ⟨r1, -, r2⟩ := sq_cube fa h0 (h1.trans (by norm_num))
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hs := (small_ser a0.le h1).1
  rw [e]
  rw [ser_s] at hs
  have c0 : 0 < val a ^ 3 := by positivity
  have cl : (1 / 2 ^ 40 : ℝ) ^ 3 ≤ val a ^ 3 := pow_le_pow_left₀ (by positivity) h0 3
  have ch : val a ^ 3 ≤ 1 / 8 := (pow_le_pow_left₀ a0.le h1 3).trans (by norm_num)
  have s0 : 0 < val a ^ 2 := by positivity
  have sh : val a ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ a0.le h1 2).trans (by norm_num)
  rw [← vq] at r2 vt
  generalize val (a * a) = p at r1 vt
  -- the arguments of the polynomial
  have w0 : 0 ≤ val a ^ 4 := by positivity
  have w1 : val a ^ 4 ≤ 1 / 16 := (pow_le_pow_left₀ a0.le h1 4).trans (by norm_num)
  have p1 : |p + val a ^ 2| ≤ 51 / 100 := by
    obtain ⟨u1, u2⟩ := abs_le.1 r1
    rw [abs_le]; norm_num at u1 u2 ⊢; constructor <;> linarith only [u1, u2, s0, sh]
  have dw : |p ^ 2 - val a ^ 4| ≤ 1 / 7 / 2 ^ 53 := by
    rw [show p ^ 2 - val a ^ 4 = (p - val a ^ 2) * (p + val a ^ 2) by ring, abs_mul]
    refine (mul_le_mul (r1.trans (mul_le_mul_of_nonneg_right sh (by norm_num))) p1 (abs_nonneg _) (by norm_num)).trans ?_
    norm_num
  have w2 : p ^ 2 ≤ 1 / 16 + 1 / 2 ^ 50 := by
    have := (abs_le.1 dw).2; norm_num at this ⊢; linarith only [this, w1]
  have hp := polyPos_spec pol_s (t := p ^ 2) (sq_nonneg _) (w2.trans (by push_cast; norm_num))
  have hl := poly_lip lip_s (s := p ^ 2) (t := val a ^ 4) (by rw [abs_of_nonneg (sq_nonneg _)]; push_cast; refine w2.trans (by norm_num))
    (by rw [abs_of_nonneg w0]; push_cast; exact w1.trans (by norm_num))
  have hb := sm_bd w0 w1
  set A := ∑ k ∈ range 11, (cS' k : ℝ) * (val a ^ 4) ^ k
  set A' := ∑ k ∈ range 11, (cS' k : ℝ) * (p ^ 2) ^ k
  set W := evw sSW (p ^ 2)
  set c := val a ^ 3
  -- `W` for `A`
  have hWA : |W - A| ≤ 6 / 1000 / 2 ^ 50 := by
    rw [show W - A = (W - A') + (A' - A) by ring]
    refine (abs_add_le _ _).trans ((add_le_add hp (hl.trans (mul_le_mul_of_nonneg_left dw (by norm_num)))).trans ?_)
    push_cast; norm_num
  have hq : |val q| ≤ c * (1 + 1 / 2 ^ 50) := by
    have := abs_add_le (val q - c) c
    rw [sub_add_cancel, abs_of_pos c0] at this; norm_num at this r2 ⊢; linarith only [this, r2, c0]
  have hql : c * (1 - 1 / 2 ^ 50) ≤ |val q| := by
    have := abs_sub_abs_le_abs_sub c (val q)
    rw [abs_sub_comm c, abs_of_pos c0] at this; norm_num at this r2 ⊢; linarith only [this, r2, c0]
  have E : |val q / 2 + val t - fresnelS (val a)| ≤ 2321 / 10000 / 2 ^ 53 * c := by
    rw [show val q / 2 + val t - fresnelS (val a) = (val t - (val q * W + (c - val q) / 2)) + (val q * (W - A)) + (val q - c) * A -
      (fresnelS (val a) - c * (1 / 2 + A)) by ring]
    have k1 : |val q * (W - A)| ≤ c * (1 + 1 / 2 ^ 50) * (6 / 1000 / 2 ^ 50) := by
      rw [abs_mul]; exact mul_le_mul hq hWA (abs_nonneg _) (by positivity)
    have k2 : |(val q - c) * A| ≤ c * (203 / 100 / 2 ^ 53) * (3 / 100) := by
      rw [abs_mul]; exact mul_le_mul r2 hb (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add vt k1)) k2)) hs).trans ?_)
    norm_num; linarith only [c0]
  have hV : 469 / 1000 * c ≤ |fresnelS (val a)| := by
    have t1 := abs_sub_abs_le_abs_sub (c * (1 / 2 + A)) (fresnelS (val a))
    rw [abs_sub_comm] at t1
    have t2 : 47 / 100 * c ≤ |c * (1 / 2 + A)| := by
      rw [abs_mul, abs_of_pos c0, mul_comm c]
      refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans' ?_) c0.le
      linarith only [(abs_le.1 hb).1]
    norm_num at hs; linarith only [t1, t2, hs, c0]
  have hu := ulp_ge (fresnelS (val a))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hh : |val q / 2 + val t - fresnelS (val a)| ≤ ulp (fresnelS (val a)) / 2 := by
    refine E.trans ?_
    norm_num at hu ⊢; linarith only [hu, hV, c0]
  have ht : |val t| ≤ 8 := by
    have k1 := abs_add_le (val t - (val q * W + (c - val q) / 2)) (val q * W + (c - val q) / 2)
    rw [sub_add_cancel] at k1
    have k2 : |W| ≤ 1 := by
      have := abs_add_le (W - A) A
      rw [sub_add_cancel] at this; norm_num at hWA; linarith only [this, hWA, hb]
    have k3 : |val q * W| ≤ c * (1 + 1 / 2 ^ 50) * 1 := by rw [abs_mul]; exact mul_le_mul hq k2 (abs_nonneg _) (by positivity)
    have k4 := abs_add_le (val q * W) ((c - val q) / 2)
    have k5 : |(c - val q) / 2| ≤ c := by
      rw [abs_div, abs_sub_comm, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num at r2 ⊢; linarith only [r2, c0]
    have k6 := vt.trans (show 31 / 2 ^ 61 * c ≤ c by norm_num; linarith only [c0])
    have k7 := k3.trans (show c * (1 + 1 / 2 ^ 50) * 1 ≤ 2 * c by norm_num; linarith only [c0])
    linarith only [k1, k7, k4, k5, k6, ch]
  obtain ⟨f, v⟩ := half_spec b fq ft (le_trans (by norm_num at cl ⊢; linarith only [cl]) hql) (hq.trans (by norm_num; linarith only [ch])) (ht.trans (by norm_num))
  exact ⟨f, by rw [v]; exact faithful hh⟩

/-- **`C(a)`** for `2^-31 ≤ a ≤ 1/2`. -/
theorem smC_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 31 ≤ val a) (h1 : val a ≤ 1 / 2) :
    Fin64 (smF b true a) ∧ |val (smF b true a) - fresnelC (val a)| ≤ ulp (fresnelC (val a)) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hs := (small_ser a0.le h1).2
  have w0 : 0 ≤ val a ^ 4 := by positivity
  have w1 : val a ^ 4 ≤ 1 / 16 := (pow_le_pow_left₀ a0.le h1 4).trans (by norm_num)
  have g : SL.Goods (val a) [smAC] [a] [val a] := by
    refine ⟨⟨fa, ?_, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩, trivial⟩
    · rw [SL.S_eq, abs_of_pos a0, show smAC.m = 2 ^ 256 from rfl, show smAC.p = 1 from rfl, pow_one, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    · rw [SL.S_eq, abs_of_pos a0, show smAC.l = 2 ^ 256 from rfl, show smAC.p = 1 from rfl, pow_one, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    · rw [sub_self, abs_zero, zero_mul]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg a0.le _)
  have ok := smCfg h0 h1
  have key : ∃ u : Binary64, smF b true a = (if b then ExecFloat.Binary.fma (-a) u a else a - a * u) ∧ Fin64 u ∧
      |val u - val a ^ 4 * evw sCW (val a ^ 4)| ≤ 1 / 2 ^ 52 * val a ^ 4 := by
    cases b
    · obtain ⟨f2, v2⟩ := er_spec ok run_c.2 g
      rw [(idC a (val a)).2] at v2
      refine ⟨out smallCOpsN [a] 0, by simp only [smF, Bool.false_eq_true, ite_false, ite_true], f2, v2.trans (mul_le_mul_of_nonneg_right ?_ w0)⟩
      push_cast; norm_num
    · obtain ⟨f2, v2⟩ := er_spec ok run_c.1 g
      rw [(idC a (val a)).1] at v2
      refine ⟨out smallCOps [a] 0, by simp only [smF, ite_true], f2, v2.trans (mul_le_mul_of_nonneg_right ?_ w0)⟩
      push_cast; norm_num
  obtain ⟨u, e, fu, eu⟩ := key
  rw [e]
  rw [ser_c] at hs
  have hp := polyPos_spec pol_c (t := val a ^ 4) w0 (w1.trans (by push_cast; norm_num))
  have hb : |∑ k ∈ range 10, (cC' k : ℝ) * (val a ^ 4) ^ k| ≤ 26 / 100 := by
    have h : ∑ j ∈ range 10, |(cC' j : ℝ)| * (1 / 16 : ℝ) ^ j ≤ 26 / 100 := by
      have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : ∑ j ∈ range 10, |cC' j| * (1 / 16) ^ j ≤ 26 / 100)
      push_cast at this; exact this
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun j _ => ?_) h)
    rw [abs_mul, abs_of_nonneg (pow_nonneg w0 j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w0 w1 j) (abs_nonneg _)
  set B := ∑ k ∈ range 10, (cC' k : ℝ) * (val a ^ 4) ^ k
  set W := evw sCW (val a ^ 4)
  set w := val a ^ 4
  set A := val a
  have eB : |val u - w * B| ≤ 1 / 12 / 2 ^ 52 := by
    rw [show val u - w * B = (val u - w * W) + w * (W - B) by ring]
    have k : |w * (W - B)| ≤ 1 / 16 * (1 / 2 ^ 56) := by
      rw [abs_mul, abs_of_nonneg w0]
      exact mul_le_mul w1 (hp.trans (by push_cast; norm_num)) (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ((add_le_add eu k).trans ?_)
    norm_num; linarith only [w1]
  have hwB : |w * B| ≤ 17 / 1000 := by
    rw [abs_mul, abs_of_nonneg w0]
    exact (mul_le_mul w1 hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hu : |val u| ≤ 18 / 1000 := by
    have := abs_add_le (val u - w * B) (w * B)
    rw [sub_add_cancel] at this; norm_num at eB; linarith only [this, eB, hwB]
  have hV : 98 / 100 * A ≤ |fresnelC A| := by
    have t1 := abs_sub_abs_le_abs_sub (A * (1 - w * B)) (fresnelC A)
    rw [abs_sub_comm] at t1
    have t2 : 982 / 1000 * A ≤ |A * (1 - w * B)| := by
      rw [abs_mul, abs_of_pos a0, mul_comm A]
      refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans' ?_) a0.le
      linarith only [(abs_le.1 hwB).2]
    norm_num at hs; linarith only [t1, t2, hs, a0]
  have hU := ulp_ge (fresnelC A)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hU
  have E : |A - A * val u - fresnelC A| ≤ 1 / 5 / 2 ^ 53 * A := by
    rw [show A - A * val u - fresnelC A = -(A * (val u - w * B)) - (fresnelC A - A * (1 - w * B)) by ring]
    have k : |-(A * (val u - w * B))| ≤ A * (1 / 12 / 2 ^ 52) := by
      rw [abs_neg, abs_mul, abs_of_pos a0]; exact mul_le_mul_of_nonneg_left eB a0.le
    refine (abs_sub _ _).trans ((add_le_add k hs).trans ?_)
    norm_num; linarith only [a0]
  have hAu : |A * val u| ≤ 18 / 1000 * A := by
    rw [abs_mul, abs_of_pos a0, mul_comm]; exact mul_le_mul_of_nonneg_right hu a0.le
  have b1 : |A - A * val u| ≤ 1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos a0]; linarith only [hAu, h1]
  cases b
  · obtain ⟨f1, v1⟩ := mul_ok fa fu (hAu.trans (by norm_num; linarith only [h1]))
    have e2 := rn_err (A * val u)
    rw [← v1] at e2
    have e3 : |A - val (a * u) - fresnelC A| ≤ 1 / 4 / 2 ^ 53 * A := by
      rw [show A - val (a * u) - fresnelC A = (A - A * val u - fresnelC A) - (val (a * u) - A * val u) by ring]
      refine (abs_sub _ _).trans ((add_le_add E e2).trans ?_)
      norm_num at hAu h0 ⊢; linarith only [hAu, h0]
    obtain ⟨f2, v2⟩ := sub_ok fa f1 (by
      have := abs_add_le (A - A * val u) (A * val u - val (a * u))
      rw [show A - A * val u + (A * val u - val (a * u)) = A - val (a * u) by ring, abs_sub_comm (A * val u)] at this
      norm_num at e2 hAu ⊢; linarith only [this, b1, e2, hAu, h1])
    refine ⟨f2, ?_⟩
    show |val (a - a * u) - _| ≤ _
    rw [v2]
    refine faithful (e3.trans ?_)
    norm_num at hU ⊢; linarith only [hU, hV, a0]
  · have e0 : val (-a) * val u + val a = A - A * val u := by rw [val_neg fa]; ring
    have f : Fin64 (ExecFloat.Binary.fma (-a) u a) := fma_fin (neg_fin fa) fu fa (by rw [e0]; exact big64 (b1.trans (by norm_num)))
    refine ⟨f, ?_⟩
    show |val (ExecFloat.Binary.fma (-a) u a) - _| ≤ _
    rw [fma_val f, e0]
    refine faithful (E.trans ?_)
    norm_num at hU ⊢; linarith only [hU, hV, a0]

end Mathri.Special.Fresnel.F64
