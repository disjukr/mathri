/-
`hypot3f_in` returns the strict enclosure of `√(x² + y² + z²)` (`inF_spec`).
-/
module

public import Mathri.Special.Hypot3.F32.IN.Fn
public import Mathri.Special.Hypot3.F32.Proof
import Mathri.Special.Cathetus.F32.Words
import Mathri.Hypot.F32.CR.Spec
import Mathri.F64.FastSum
import Mathri.F64.Next
import Mathri.F64.Sign
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Special.Hypot3.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Hypot.F32
open Mathri.Special.Hypot3
open Mathri.Hypot (IsInf32 ovf32)
open Mathri.F32 (inf32 zero32 EnclX)
open Mathri.Special.Cathetus.F32 (wAbs_toNat fin_iff_wAbs inf_iff_wAbs nan_wAbs)
open Mathri.Special.NearIn (down up word32 enclX_down enclX_up)

set_option exponentiation.threshold 2000

/-- The conditions of `side_spec` for `c = j·U` near `S`, `big = a²·U²` the largest of three squares. -/
private theorem cond {U S c big : ℝ} {j a : ℤ} (U0 : 0 < U) (hc : c = j * U)
    (hb : big = (a : ℝ) ^ 2 * U ^ 2) (j0 : 0 < j) (S0 : 0 < S) (herr : |c - S| ≤ S / 2 ^ 24 + U / 2)
    (h1 : big ≤ S ^ 2) (h2 : S ^ 2 ≤ 3 * big) : big ≤ 2 * c ^ 2 ∧ c ^ 2 ≤ 4 * big := by
  obtain ⟨t, ht⟩ : ∃ t, S = t * U := ⟨S / U, by field_simp⟩
  have t0 : 0 < t := pos_of_mul_pos_left (ht ▸ S0) U0.le
  have U2 : 0 < U ^ 2 := by positivity
  rw [hb, ht, mul_pow] at h1 h2
  have h1' : (a : ℝ) ^ 2 ≤ t ^ 2 := le_of_mul_le_mul_right h1 U2
  have h2' : t ^ 2 ≤ 3 * (a : ℝ) ^ 2 := le_of_mul_le_mul_right (by linarith only [h2]) U2
  have e1 : |(j : ℝ) - t| ≤ t / 2 ^ 24 + 1 / 2 := by
    have : |(j : ℝ) - t| * U ≤ (t / 2 ^ 24 + 1 / 2) * U := by
      rw [← abs_of_pos U0, ← abs_mul, abs_of_pos U0, sub_mul, ← hc, ← ht]
      refine herr.trans (le_of_eq ?_)
      rw [ht]; ring
    exact le_of_mul_le_mul_right this U0
  have e2 := abs_le.1 e1
  have key : (a : ℝ) ^ 2 ≤ 2 * (j : ℝ) ^ 2 ∧ (j : ℝ) ^ 2 ≤ 4 * (a : ℝ) ^ 2 := by
    by_cases hj : 4 ≤ j
    · have j4 : (4 : ℝ) ≤ j := by exact_mod_cast hj
      have lo : 87 / 100 * (j : ℝ) ≤ t := by linarith only [e2.1, e2.2, j4, t0]
      have hi : t ≤ 113 / 100 * (j : ℝ) := by linarith only [e2.1, e2.2, j4, t0]
      have l2 := pow_le_pow_left₀ (by positivity) lo 2
      have u2 := pow_le_pow_left₀ t0.le hi 2
      rw [mul_pow] at l2 u2
      have q := sq_nonneg (j : ℝ)
      constructor
      · linarith only [h1', u2, q]
      · linarith only [h2', l2, q]
    · have a0 : 0 < a ^ 2 := by
        have : (0 : ℝ) < (a : ℝ) ^ 2 := by
          have := pow_pos t0 2
          linarith only [this, h2']
        exact_mod_cast this
      have a1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast (show (1 : ℤ) ≤ a ^ 2 by omega)
      have hi : t ≤ 100001 / 100000 * ((j : ℝ) + 1 / 2) := by
        have j0' : (0 : ℝ) < j := by exact_mod_cast j0
        linarith only [e2.1, e2.2, t0, j0']
      have u2 := pow_le_pow_left₀ t0.le hi 2
      have b := h1'.trans u2
      have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj' with rfl | rfl | rfl
      · have : a ^ 2 < 3 := by
          have : (a : ℝ) ^ 2 < 3 := b.trans_lt (by norm_num)
          exact_mod_cast this
        have : (a : ℝ) ^ 2 ≤ 2 := by exact_mod_cast (show a ^ 2 ≤ 2 by omega)
        push_cast
        constructor <;> linarith only [this, a1]
      · have : (a : ℝ) ^ 2 ≤ 8 := b.trans (by norm_num)
        push_cast
        constructor <;> linarith only [this, a1]
      · have : (a : ℝ) ^ 2 ≤ 18 := b.trans (by norm_num)
        have lo : (249 / 100 : ℝ) ≤ t := by
          push_cast at e2
          linarith only [e2.1, e2.2, t0]
        have l2 := pow_le_pow_left₀ (by norm_num) lo 2
        have : (2 : ℝ) < (a : ℝ) ^ 2 := by
          have := l2.trans h2'
          norm_num at this
          linarith only [this]
        have : (2 : ℤ) < a ^ 2 := by exact_mod_cast this
        have : (3 : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast (show (3 : ℤ) ≤ a ^ 2 by omega)
        push_cast
        constructor <;> linarith only [‹(a : ℝ) ^ 2 ≤ 18›, this]
  rw [hb, hc, mul_pow]
  constructor
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right key.1 U2.le
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right key.2 U2.le

set_option maxRecDepth 8000 in
/-- The ends of a finite `c > 0` nearest to `h`. -/
private theorem endsF_encl {c : Binary32} {P Q R : Binary64} {N S : ℝ} (hc : F32.Fin32 c)
    (c0 : 0 < F32.val c) (hr : Model.roundAt F32.fmt S = F32.val c)
    (hS : (2 : ℝ) ^ (-149 : ℤ) ≤ S) (hSN : S ^ 2 = N) (sP : Sq P) (sQ : Sq Q) (sR : Sq R)
    (hN : N = val P + val Q + val R) :
    EnclX (endsF c P Q R).1 (endsF c P Q R).2 S := by
  have S0 : 0 < S := (two_zpow_pos _).trans_le hS
  have hN0 : 0 < N := hSN ▸ pow_pos S0 2
  obtain ⟨shi, vhi⟩ := max_spec sP sQ
  obtain ⟨slo, vlo⟩ := min_spec sP sQ
  obtain ⟨stm, vtm⟩ := min_spec shi sR
  obtain ⟨sbig, vbig⟩ := max_spec shi sR
  obtain ⟨smid, vmid⟩ := max_spec slo stm
  obtain ⟨ssm, vsm⟩ := min_spec slo stm
  unfold endsF
  dsimp only
  set big := maxW (maxW P Q) R with hbigd
  set mid := maxW (minW P Q) (minW (maxW P Q) R) with hmidd
  set sm := minW (minW P Q) (minW (maxW P Q) R) with hsmd
  have esum : val big + val mid + val sm = N := by
    have a := max_add_min (val P) (val Q)
    have b := max_add_min (val (maxW P Q)) (val R)
    have d := max_add_min (val (minW P Q)) (val (minW (maxW P Q) R))
    rw [← vhi, ← vlo] at a
    rw [← vbig, ← vtm] at b
    rw [← vmid, ← vsm] at d
    rw [hN]; linarith only [a, b, d]
  have le1 : val sm ≤ val mid := by rw [vsm, vmid]; exact min_le_max
  have le2 : val mid ≤ val big := by
    rw [vmid, vbig, vlo, vtm, vhi]
    exact max_le (min_le_max.trans (le_max_left _ _))
      ((min_le_right _ _).trans (le_max_right _ _))
  -- `C` and its neighbours
  obtain ⟨fC, vC⟩ : Fin64 (X64 c) ∧ val (X64 c) = F32.val c := by
    obtain ⟨h1, h2⟩ := ext_spec (F32.abs_fin hc)
    exact ⟨h1, (h2.trans (F32.val_abs hc)).trans (abs_of_pos c0)⟩
  have c149 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.val c := by
    have g : F32.OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := by
      simpa using F32.onGrid_of_int 1 (-149) (by norm_num) le_rfl
    rw [← hr, ← F32.roundAt_of_onGrid g]; exact Model.roundAt_mono F32.fmt hS
  have hC : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (X64 c) := by
    rw [vC]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans c149
  obtain ⟨w63, w52, wv⟩ := pos_word fC hC
  have ew : (word (X64 c)).toNat = ExecFloat.Binary.toNatBits (X64 c) := toNat_ofNat_bits _
  have wC : (ExecFloat.Binary.ofNatBits (word (X64 c)).toNat : Binary64) = X64 c := by
    rw [ew, ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨j, hj⟩ := F32_onGrid_int (F32.onGrid_val hc)
  have j0 : 0 < j := by
    have : (0 : ℝ) < (j : ℝ) := pos_of_mul_pos_left (hj ▸ c0) (two_zpow_pos _).le
    exact_mod_cast this
  -- the form `j·2^f` with `j < 2^25`
  obtain ⟨M, f, hM, hM24, hf⟩ := F32.onGrid_val hc
  have M0 : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := pos_of_mul_pos_left (hM ▸ c0) (two_zpow_pos _).le
    exact_mod_cast this
  have M25 : M < 2 ^ 25 := lt_of_le_of_lt (le_abs_self _) (hM24.trans (by norm_num))
  -- the conditions
  obtain ⟨-, -, k, e, vb, hk, he, -⟩ := sbig
  have hbig : val big = ((k * 2 ^ (e + 149).toNat : ℤ) : ℝ) ^ 2 * (2 ^ (-149 : ℤ)) ^ 2 := by
    have t : (2 : ℝ) ^ e = 2 ^ (e + 149).toNat * 2 ^ (-149 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) (e + 149).toNat, Int.toNat_of_nonneg (by omega),
        ← zpow_add₀ (by norm_num)]
      congr 1; ring
    rw [vb, mul_comm (2 : ℤ) e, zpow_mul, zpow_two, t]; push_cast; ring
  have herr : |F32.val c - S| ≤ S / 2 ^ 24 + 2 ^ (-149 : ℤ) / 2 := by
    have := F32.round_err S
    rw [hr, abs_of_pos S0] at this
    refine this.trans (le_of_eq ?_)
    have a : F32.u * S = S / 2 ^ 24 := by
      rw [show F32.u = 1 / 2 ^ 24 by unfold F32.u; norm_num]; ring
    have b : F32.η = 2 ^ (-149 : ℤ) / 2 := by
      rw [show F32.η = 2 ^ (-150 : ℤ) from rfl, show (-149 : ℤ) = -150 + 1 by norm_num,
        zpow_add_one₀ (by norm_num)]; ring
    rw [a, b]
  have q1 := sq_nn smid
  have q2 := sq_nn ssm
  have conds := cond (two_zpow_pos (-149)) hj hbig j0 S0 herr
    (by rw [hSN]; linarith only [esum, q1, q2]) (by rw [hSN]; linarith only [esum, le1, le2])
  have sbig' : Sq big := by
    obtain ⟨a, b⟩ := max_spec shi sR
    exact a
  have sd := side_spec (mb := word (X64 c)) sbig' smid ssm le1 (by rw [wC]; exact fC)
    (j := M) (f := f) (by rw [wC, vC]; exact hM) M0 M25 (by omega)
    (by rw [wC, vC]; exact conds.1) (by rw [wC, vC]; exact conds.2)
  dsimp only at sd
  rw [esum, wC, vC] at sd
  obtain ⟨tie, above, below⟩ := sd
  -- the neighbours of `C`
  have w1 : (word (X64 c) - 1#64).toNat = ExecFloat.Binary.toNatBits (X64 c) - 1 := by
    rw [BitVec.toNat_sub, ew, show (1#64).toNat = 1 from rfl]; omega
  have w2 : (word (X64 c) + 1#64).toNat = ExecFloat.Binary.toNatBits (X64 c) + 1 := by
    rw [BitVec.toNat_add, ew, show (1#64).toNat = 1 from rfl]; omega
  have big52 : 2 ^ 52 + 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (X64 c) := by
    by_contra hh
    have h1 := (wordAbs_bounds (ExecFloat.Binary.toNatBits (X64 c))).2
    rw [← wv] at h1
    have : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits (X64 c) / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤
        2 ^ (-149 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [vC] at h1
    exact lt_irrefl _ (c149.trans_lt (h1.trans_le this))
  have small : ExecFloat.Binary.toNatBits (X64 c) < 2046 * 2 ^ 52 := by
    by_contra hh
    have h1 := (wordAbs_bounds (ExecFloat.Binary.toNatBits (X64 c))).1
    rw [← wv, vC] at h1
    have h2 : (2 : ℝ) ^ (200 : ℤ) ≤
        2 ^ (((ExecFloat.Binary.toNatBits (X64 c) / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : F32.val c ≤ 2 ^ (200 : ℤ) := by
      refine (le_abs_self _).trans ((F32.abs_val_le_max hc).trans ?_)
      unfold F32.maxR; rw [F32.posMax_eq]; norm_num
    have h4 : (2 : ℝ) ^ (200 : ℤ) < 2 ^ (201 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    have h5 : (2 : ℝ) ^ (201 : ℤ) ≤
        2 ^ (((ExecFloat.Binary.toNatBits (X64 c) / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact lt_irrefl _ (h3.trans_lt (h4.trans_le (h5.trans h1)))
  have nb : ∀ v : ℕ, 2 ^ 52 ≤ v → v < 2047 * 2 ^ 52 →
      Fin64 (ExecFloat.Binary.ofNatBits v : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits v : Binary64) = wordAbs v := by
    intro v a b
    obtain ⟨g1, g2⟩ := word_val (v := v) (by omega) (by omega) (by omega)
    exact ⟨g1, g2⟩
  obtain ⟨fp, vp⟩ := nb (ExecFloat.Binary.toNatBits (X64 c) - 1) (by omega) (by omega)
  obtain ⟨fn, vn⟩ := nb (ExecFloat.Binary.toNatBits (X64 c) + 1) (by omega) (by omega)
  have lp : val (ExecFloat.Binary.ofNatBits (word (X64 c) - 1#64).toNat : Binary64) < val (X64 c) := by
    rw [w1, vp, wv]; exact wordAbs_lt (by omega) (by omega)
  have ln : val (X64 c) < val (ExecFloat.Binary.ofNatBits (word (X64 c) + 1#64).toNat : Binary64) := by
    rw [w2, vn, wv]; exact wordAbs_lt w52 (by omega)
  have fp' : Fin64 (ExecFloat.Binary.ofNatBits (word (X64 c) - 1#64).toNat : Binary64) := w1 ▸ fp
  have fn' : Fin64 (ExecFloat.Binary.ofNatBits (word (X64 c) + 1#64).toNat : Binary64) := w2 ▸ fn
  simp only [decide_eq_true_eq]
  rcases lt_trichotomy (F32.val c ^ 2) N with h | h | h
  · have lt : F32.val c < S := (pow_lt_pow_iff_left₀ c0.le S0.le two_ne_zero).1 (hSN ▸ h)
    rw [below h]
    have a : ¬ (ExecFloat.Binary.ofNatBits (word (X64 c) + 1#64).toNat : Binary64) < X64 c := by
      rw [lt_iff fn' fC]; exact ln.not_gt
    have b : X64 c < (ExecFloat.Binary.ofNatBits (word (X64 c) + 1#64).toNat : Binary64) :=
      (lt_iff fC fn').2 ln
    rw [ite_eq_right a, ite_eq_left b]
    exact enclX_up hc c0 hr hS lt
  · have eS : S = F32.val c := (pow_left_inj₀ S0.le c0.le two_ne_zero).1 (hSN.trans h.symm)
    rw [tie h]
    have a : ¬ X64 c < X64 c := by rw [lt_iff fC fC]; exact lt_irrefl _
    rw [ite_eq_right a, ite_eq_right a, eS]
    exact F32.enclX_self hc
  · have lt : S < F32.val c := (pow_lt_pow_iff_left₀ S0.le c0.le two_ne_zero).1 (hSN ▸ h)
    rw [above h]
    have a : (ExecFloat.Binary.ofNatBits (word (X64 c) - 1#64).toNat : Binary64) < X64 c :=
      (lt_iff fp' fC).2 lp
    have b : ¬ X64 c < (ExecFloat.Binary.ofNatBits (word (X64 c) - 1#64).toNat : Binary64) := by
      rw [lt_iff fC fp']; exact lp.not_gt
    rw [ite_eq_left a, ite_eq_right b]
    exact enclX_down hc c0 hr hS lt

/-- `[max, +∞]` above the largest finite value. -/
private theorem encl_ovf {S : ℝ} (hS : ovf32 ≤ S) : EnclX max32 inf32 S := by
  have fm : F32.Fin32 max32 := by decide +kernel
  have vm : F32.val max32 = F32.maxR := by
    unfold F32.maxR
    rfl
  have big : F32.maxR < S := by
    refine lt_of_lt_of_le ?_ hS
    unfold F32.maxR; rw [F32.posMax_eq, ovf32_eq]; norm_num
  have m0 : (0 : ℝ) < F32.maxR := by unfold F32.maxR; rw [F32.posMax_eq]; norm_num
  have none : ∀ z : Binary32, F32.Fin32 z → F32.val z < S := fun z hz =>
    ((le_abs_self _).trans (F32.abs_val_le_max hz)).trans_lt big
  refine F32.enclX_of ⟨.inr ⟨fm, vm ▸ big.le⟩, .inl rfl, fun z hz h1 _ => ?_⟩
    (fun z hz e => (none z hz).ne e) (fun _ _ h => ?_) (fun h => ?_)
  · rcases h1 with h1 | ⟨-, h1⟩
    · exact absurd h1 (by decide +kernel)
    exact absurd ((le_abs_self _).trans (F32.abs_val_le_max hz)) (not_le.2 (vm ▸ h1))
  · rw [vm] at h; exact absurd h m0.ne'
  · exact absurd h (not_lt.2 (m0.trans big).le)

/-- **`hypot3f_in` encloses strictly**, and its ends are those of `hypot3f_cr` elsewhere. -/
theorem inF_spec : Spec32In inF := by
  have T : ∀ x : Binary32, (wAbs x).toNat < 2 ^ 31 := fun x => by
    rw [wAbs_toNat]; exact Nat.mod_lt _ (by norm_num)
  have test : ∀ x y z : Binary32,
      (((wAbs x + 0x800000#32) ||| (wAbs y + 0x800000#32)) ||| (wAbs z + 0x800000#32)).toNat <
        (0x80000000#32).toNat ↔ F32.Fin32 x ∧ F32.Fin32 y ∧ F32.Fin32 z := by
    intro x y z
    rw [fin_iff_wAbs, fin_iff_wAbs, fin_iff_wAbs]
    have e : ∀ x : Binary32, (wAbs x + 0x800000#32).toNat = (wAbs x).toNat + 2 ^ 23 := fun x => by
      have := T x
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_or, BitVec.toNat_or, e, e, e, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
    have hx := T x
    have hy := T y
    have hz := T z
    constructor
    · intro h
      have h1 := Nat.left_le_or.trans_lt h
      have h3 := Nat.right_le_or.trans_lt h
      have h2 := Nat.left_le_or.trans_lt h1
      have h4 := Nat.right_le_or.trans_lt h1
      omega
    · intro ⟨h1, h2, h3⟩
      exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (by omega) (by omega)) (by omega)
  have cr := hypF_spec
  obtain ⟨-, -, e1, e2, e3⟩ := cr
  have offK : ∀ x y z : Binary32, ¬ (F32.Fin32 x ∧ F32.Fin32 y ∧ F32.Fin32 z) →
      inF x y z = (hypF x y z, hypF x y z) := by
    intro x y z h
    unfold inF
    rw [ite_eq_right (fun c => h ((test x y z).1 (of_decide_eq_true c)))]
  have onK : ∀ x y z : Binary32, F32.Fin32 x → F32.Fin32 y → F32.Fin32 z →
      inF x y z = finF (ker x y z) (sqF x) (sqF y) (sqF z) := by
    intro x y z hx hy hz
    unfold inF
    rw [ite_eq_left (decide_eq_true ((test x y z).2 ⟨hx, hy, hz⟩))]
  -- all three zero
  have zeros : ∀ x y z : Binary32, F32.Fin32 x → F32.Fin32 y → F32.Fin32 z → F32.val x = 0 →
      F32.val y = 0 → F32.val z = 0 → inF x y z = (zero32, zero32) := by
    intro x y z hx hy hz x0 y0 z0
    have k0 : ker x y z = zero32 := by
      have := e3 x y z hx hy hz x0 y0 z0
      unfold hypF at this
      rwa [ite_eq_left (decide_eq_true ((test x y z).2 ⟨hx, hy, hz⟩))] at this
    rw [onK x y z hx hy hz, k0]
    unfold finF
    rw [ite_eq_left (by decide +kernel)]
  have inf_fin : ∀ x : Binary32, IsInf32 x → ¬ F32.Fin32 x := by
    intro x h f
    have a := (fin_iff_wAbs x).1 f
    have b : (wAbs x).toNat = 0x7f800000 := by rw [(inf_iff_wAbs x).1 h]; rfl
    omega
  have nan_fin : ∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ¬ F32.Fin32 x := by
    intro x h f
    have a := (fin_iff_wAbs x).1 f
    have b := nan_wAbs h
    omega
  have ends : ∀ g : Binary32 → Binary32 → Binary32 → Binary32,
      (∀ x y z, ¬ (F32.Fin32 x ∧ F32.Fin32 y ∧ F32.Fin32 z) → g x y z = hypF x y z) →
      (∀ x y z, F32.Fin32 x → F32.Fin32 y → F32.Fin32 z → F32.val x = 0 → F32.val y = 0 →
        F32.val z = 0 → g x y z = zero32) → Ends32 g := by
    intro g hg hz
    refine ⟨fun x y z h => ?_, fun x y z h hn => ?_, hz⟩
    · rw [hg x y z (fun c => h.elim (fun i => inf_fin x i c.1)
        (fun i => i.elim (fun i => inf_fin y i c.2.1) (fun i => inf_fin z i c.2.2)))]
      exact e1 x y z h
    · rw [hg x y z (fun c => h.elim (fun i => nan_fin x i c.1)
        (fun i => i.elim (fun i => nan_fin y i c.2.1) (fun i => nan_fin z i c.2.2)))]
      exact e2 x y z h hn
  refine ⟨fun x y z hx hy hz => ?_,
    ends _ (fun x y z h => by rw [offK x y z h]) (fun x y z a b c d e f => by rw [zeros x y z a b c d e f]),
    ends _ (fun x y z h => by rw [offK x y z h]) (fun x y z a b c d e f => by rw [zeros x y z a b c d e f])⟩
  by_cases h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2
  swap
  · have q := sq_nonneg (F32.val x)
    have r := sq_nonneg (F32.val y)
    have t := sq_nonneg (F32.val z)
    have x0 : F32.val x = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith only [h0, q, r, t])
    have y0 : F32.val y = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith only [h0, q, r, t])
    have z0 : F32.val z = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith only [h0, q, r, t])
    have n0 : norm3 (F32.val x) (F32.val y) (F32.val z) = 0 := by rw [norm3, x0, y0, z0]; norm_num
    have v0 : F32.val zero32 = 0 := by
      have h' : ExecFloat.Binary.toRat? (zero32 : Binary32) = some 0 := by decide +kernel
      simpa using ExecFloat.Binary.toReal_of_toRat?_eq_some h'
    have E := F32.enclX_self (c := zero32) (by decide +kernel)
    rw [v0] at E
    rw [zeros x y z hx hy hz x0 y0 z0, n0]; exact E
  obtain ⟨k1, k2⟩ := ker_spec hx hy hz
  rw [onK x y z hx hy hz]
  have sP := sq_sqF hx
  have sQ := sq_sqF hy
  have sR := sq_sqF hz
  have vP := (sqF_spec hx).2
  have vQ := (sqF_spec hy).2
  have vR := (sqF_spec hz).2
  -- `h ≥ 2^-149`
  have gap : (2 : ℝ) ^ (-149 : ℤ) ≤ norm3 (F32.val x) (F32.val y) (F32.val z) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← zpow_natCast, ← zpow_mul, show (-149 : ℤ) * ((2 : ℕ) : ℤ) = -298 by norm_num]
    have q := sq_nonneg (F32.val x)
    have r := sq_nonneg (F32.val y)
    have t := sq_nonneg (F32.val z)
    have one : ∀ a : Binary64, Sq a → val a ≠ 0 → (2 : ℝ) ^ (-298 : ℤ) ≤ val a :=
      fun a s n => (sq_low s).resolve_left n
    simp only [← vP, ← vQ, ← vR] at h0 q r t ⊢
    by_cases a : val (sqF x) = 0
    · by_cases b : val (sqF y) = 0
      · have c : val (sqF z) ≠ 0 := fun c => by rw [a, b, c] at h0; norm_num at h0
        have := one _ sR c
        linarith only [this, q, r]
      · have := one _ sQ b
        linarith only [this, q, t]
    · have := one _ sP a
      linarith only [this, r, t]
  have hh0 : 0 < norm3 (F32.val x) (F32.val y) (F32.val z) := (two_zpow_pos _).trans_le gap
  by_cases ho : norm3 (F32.val x) (F32.val y) (F32.val z) < ovf32
  swap
  · rw [k2 (not_lt.1 ho)]
    unfold finF
    rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
    exact encl_ovf (not_lt.1 ho)
  obtain ⟨fc, vc⟩ := k1 ho
  have c0 : 0 < F32.val (ker x y z) := by
    have g : F32.OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := by
      simpa using F32.onGrid_of_int 1 (-149) (by norm_num) le_rfl
    refine lt_of_lt_of_le (two_zpow_pos (-149)) ?_
    rw [vc, ← F32.roundAt_of_onGrid g]
    exact Model.roundAt_mono F32.fmt gap
  obtain ⟨w0, w1⟩ := F32.word_pos fc c0
  have e32 : (word32 (ker x y z)).toNat = ExecFloat.Binary.toNatBits (ker x y z) := by
    rw [word32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mathri.F32.bits32_lt _)]
  have n1 : word32 (ker x y z) ≠ 0#32 := fun h => by
    have := congrArg BitVec.toNat h
    rw [e32] at this
    exact w0.ne' this
  have n2 : word32 (ker x y z) ≠ 0x7f800000#32 := fun h => by
    have := congrArg BitVec.toNat h
    rw [e32] at this
    exact w1.ne this
  unfold finF
  rw [ite_eq_right (fun c => n1 (of_decide_eq_true c)), ite_eq_right (fun c => n2 (of_decide_eq_true c))]
  exact endsF_encl fc c0 vc.symm gap (Real.sq_sqrt (by positivity)) sP sQ sR
    (by rw [vP, vQ, vR])

end Mathri.Special.Hypot3.F32
