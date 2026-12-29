/-
`cathetusf_in` returns the strict enclosure of `√(x² − y²)` (`inF_spec`).
-/
module

public import Mathri.Special.Cathetus.F32.IN.Fn
public import Mathri.Special.Cathetus.F32.Proof
import Mathri.Hypot.F32.CR.Spec
import Mathri.F64.FastSum
import Mathri.F64.Cvt
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Special.Cathetus.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Hypot.F32
open Mathri.F32 (EnclX)
open Mathri.Special.NearIn (down up enclX_down enclX_up)

set_option exponentiation.threshold 2000

/-- The ends on the side of `h` that `d` gives. -/
private theorem endsF_encl {c : Binary32} {d : Binary64} {N S : ℝ} (hc : F32.Fin32 c)
    (c0 : 0 < F32.val c) (hr : Model.roundAt F32.fmt S = F32.val c)
    (hS : (2 : ℝ) ^ (-149 : ℤ) ≤ S) (hSN : S ^ 2 = N) (fd : Fin64 d)
    (dlt : val d < 0 ↔ N < F32.val c ^ 2) (dgt : 0 < val d ↔ F32.val c ^ 2 < N) :
    EnclX (endsF c d).1 (endsF c d).2 S := by
  have S0 : 0 ≤ S := (two_zpow_pos _).le.trans hS
  have fz : Fin64 (ExecFloat.Binary.ofNatBits 0 : Binary64) := by decide +kernel
  have vz : val (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := by
    have : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits 0 : Binary64) = some 0 := by
      decide +kernel
    simpa [val] using ExecFloat.Binary.toReal_of_toRat?_eq_some this
  have e1 : (d < ExecFloat.Binary.ofNatBits 0) ↔ N < F32.val c ^ 2 := by rw [lt_iff fd fz, vz, dlt]
  have e2 : ((ExecFloat.Binary.ofNatBits 0 : Binary64) < d) ↔ F32.val c ^ 2 < N := by
    rw [lt_iff fz fd, vz, dgt]
  unfold endsF
  simp only [decide_eq_true_eq, e1, e2]
  rcases lt_trichotomy N (F32.val c ^ 2) with h | h | h
  · have lt : S < F32.val c := (pow_lt_pow_iff_left₀ S0 c0.le two_ne_zero).1 (hSN ▸ h)
    rw [ite_eq_left h, ite_eq_right h.not_gt]; exact enclX_down hc c0 hr hS lt
  · have eS : S = F32.val c := (pow_left_inj₀ S0 c0.le two_ne_zero).1 (hSN.trans h)
    rw [ite_eq_right h.not_lt, ite_eq_right h.not_gt, eS]; exact F32.enclX_self hc
  · have lt : F32.val c < S := (pow_lt_pow_iff_left₀ c0.le S0 two_ne_zero).1 (hSN ▸ h)
    rw [ite_eq_right h.not_gt, ite_eq_left h]; exact enclX_up hc c0 hr hS lt

set_option maxRecDepth 8000 in
/-- `s − c²` is exact. From `c = 2^-147` up this is Sterbenz's lemma; below (where `c` may be
subnormal, and `s` up to `2.25·c²`), `s` is exact and both are small multiples of `2^-298`. -/
private theorem sub_sq_exact {c : Binary32} {s m : Binary64} {S : ℝ} {a b : ℤ} (hc : F32.Fin32 c)
    (c0 : 0 < F32.val c) (hr : Model.roundAt F32.fmt S = F32.val c) (S0 : 0 ≤ S)
    (hab : S ^ 2 = ((a ^ 2 - b ^ 2 : ℤ) : ℝ) * 2 ^ (-298 : ℤ))
    (fs : Fin64 s) (vs : val s = Model.roundAt fmt (S ^ 2)) (fm : Fin64 m)
    (vm : val m = F32.val c ^ 2) : Model.roundAt fmt (val s - val m) = val s - val m := by
  have e298 : (2 : ℝ) ^ (-298 : ℤ) = 2 ^ (-149 : ℤ) * 2 ^ (-149 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have p149 := two_zpow_pos (-149 : ℤ)
  by_cases big : (2 : ℝ) ^ (-147 : ℤ) ≤ F32.val c
  · have err := F32.round_err S
    rw [hr, abs_of_nonneg S0] at err
    have eη : (F32.η : ℝ) ≤ F32.val c / 8 := by
      have : (F32.η : ℝ) = 2 ^ (-147 : ℤ) / 8 := by unfold F32.η; norm_num [zpow_neg]
      rw [this]; exact div_le_div_of_nonneg_right big (by norm_num)
    have eu : (F32.u : ℝ) * S ≤ S / 16 := by
      have : (F32.u : ℝ) ≤ 1 / 16 := by unfold F32.u; norm_num [zpow_neg]
      exact (mul_le_mul_of_nonneg_right this S0).trans_eq (by ring)
    obtain ⟨l, r⟩ := abs_le.1 err
    generalize (F32.u : ℝ) * S = p at eu l r
    generalize (F32.η : ℝ) = q at eη l r
    have lo : 3 / 4 * F32.val c ≤ S := by linarith only [r, eη, eu, c0]
    have hi : S ≤ 5 / 4 * F32.val c := by linarith only [l, eη, eu, c0]
    have lo2 : F32.val c ^ 2 / 2 ≤ S ^ 2 := by
      have := pow_le_pow_left₀ (by linarith only [c0]) lo 2
      nlinarith only [this, sq_nonneg (F32.val c)]
    have hi2 : S ^ 2 ≤ 2 * F32.val c ^ 2 := by
      have := pow_le_pow_left₀ S0 hi 2
      nlinarith only [this, sq_nonneg (F32.val c)]
    obtain ⟨M, E, hv, hM, hE⟩ := F32.onGrid_val hc
    have MM : |M * M| < 2 ^ 53 := by
      rw [abs_mul]
      have : |M| * |M| < 2 ^ 24 * 2 ^ 24 := mul_lt_mul'' hM hM (abs_nonneg _) (abs_nonneg _)
      omega
    have g1 : OnGrid (F32.val c ^ 2 / 2) := by
      refine ⟨M * M, 2 * E - 1, ?_, MM, by omega⟩
      rw [hv, zpow_sub_one₀ (by norm_num), show (2 : ℤ) * E = E + E by ring, zpow_add₀ (by norm_num)]
      push_cast; ring
    have g2 : OnGrid (2 * F32.val c ^ 2) := by
      refine ⟨M * M, 2 * E + 1, ?_, MM, by omega⟩
      rw [hv, zpow_add_one₀ (by norm_num), show (2 : ℤ) * E = E + E by ring, zpow_add₀ (by norm_num)]
      push_cast; ring
    have l1 : F32.val c ^ 2 / 2 ≤ val s := by
      rw [vs, ← roundAt_of_onGrid g1]; exact Model.roundAt_mono fmt lo2
    have l2 : val s ≤ 2 * F32.val c ^ 2 := by
      rw [vs, ← roundAt_of_onGrid g2]; exact Model.roundAt_mono fmt hi2
    exact sterbenz (onGrid_val fs) (onGrid_val fm) (by rw [vm]; exact l2)
      (by rw [vm]; linarith only [l1])
  · obtain ⟨j, hj⟩ := F32_onGrid_int (F32.onGrid_val hc)
    have e147 : (2 : ℝ) ^ (-147 : ℤ) = 4 * 2 ^ (-149 : ℤ) := by norm_num [zpow_neg]
    have j0 : 0 < j := by
      have : (0 : ℝ) < j := pos_of_mul_pos_left (hj ▸ c0) p149.le
      exact_mod_cast this
    have j4 : j < 4 := by
      have : (j : ℝ) < 4 := lt_of_mul_lt_mul_right (by
        rw [← hj, ← e147]; exact not_le.1 big) p149.le
      exact_mod_cast this
    have Sb : S < 2 * 2 ^ (-147 : ℤ) := by
      by_contra h
      have g : F32.OnGrid (2 * (2 : ℝ) ^ (-147 : ℤ)) := by
        have : 2 * (2 : ℝ) ^ (-147 : ℤ) = ((1 : ℤ) : ℝ) * 2 ^ (-146 : ℤ) := by norm_num [zpow_neg]
        rw [this]; exact F32.onGrid_of_int 1 (-146) (by norm_num) (by norm_num)
      have := Model.roundAt_mono F32.fmt (not_lt.1 h)
      rw [hr, F32.roundAt_of_onGrid g] at this
      linarith only [this, not_le.1 big, two_zpow_pos (-147 : ℤ)]
    have k64 : a ^ 2 - b ^ 2 < 64 := by
      have e8 : 2 * (2 : ℝ) ^ (-147 : ℤ) = 8 * 2 ^ (-149 : ℤ) := by rw [e147]; ring
      have : S ^ 2 < (8 * 2 ^ (-149 : ℤ)) ^ 2 := pow_lt_pow_left₀ (e8 ▸ Sb) S0 two_ne_zero
      rw [hab] at this
      have : ((a ^ 2 - b ^ 2 : ℤ) : ℝ) < 64 := lt_of_mul_lt_mul_right (by
        rw [show (64 : ℝ) * 2 ^ (-298 : ℤ) = (8 * 2 ^ (-149 : ℤ)) ^ 2 by rw [e298]; ring]
        exact this) (two_zpow_pos (-298 : ℤ)).le
      exact_mod_cast this
    have k0 : 0 ≤ a ^ 2 - b ^ 2 := by
      have : (0 : ℝ) ≤ ((a ^ 2 - b ^ 2 : ℤ) : ℝ) :=
        nonneg_of_mul_nonneg_left (hab ▸ sq_nonneg S) (two_zpow_pos _)
      exact_mod_cast this
    have es : val s = ((a ^ 2 - b ^ 2 : ℤ) : ℝ) * 2 ^ (-298 : ℤ) := by
      rw [vs, hab]
      exact roundAt_of_onGrid (onGrid_of_int _ _ (by rw [abs_of_nonneg k0]; omega) (by norm_num))
    have j2 : j ^ 2 ≤ 9 := by nlinarith only [j0, j4]
    have e : val s - val m = ((a ^ 2 - b ^ 2 - j ^ 2 : ℤ) : ℝ) * 2 ^ (-298 : ℤ) := by
      rw [es, vm, hj, e298]; push_cast; ring
    rw [e]
    have j20 := sq_nonneg j
    refine roundAt_of_onGrid (onGrid_of_int _ _ ?_ (by norm_num))
    rw [abs_lt]; omega

/-- The test of the kernel path. -/
private theorem test_fin {x y : Binary32}
    (h : ((wAbs x - wAbs y - 1#32) ||| (wAbs x + 0x800000#32)).toNat < (0x80000000#32).toNat) :
    F32.Fin32 x ∧ F32.Fin32 y ∧ |F32.val y| < |F32.val x| := by
  have T : ∀ x : Binary32, (wAbs x).toNat < 2 ^ 31 := fun x => by
    rw [Mathri.Special.Cathetus.F32.wAbs_toNat]; exact Nat.mod_lt _ (by norm_num)
  have hx := T x
  have hy := T y
  have ex : (wAbs x + 0x800000#32).toNat = (wAbs x).toNat + 2 ^ 23 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have ed : (wAbs x - wAbs y - 1#32).toNat =
      ((2 ^ 32 - 1) + (((2 ^ 32 - (wAbs y).toNat) + (wAbs x).toNat) % 2 ^ 32)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub]; rfl
  rw [BitVec.toNat_or, ex, ed, show (0x80000000#32).toNat = 2 ^ 31 from rfl] at h
  have h1 := Nat.left_le_or.trans_lt h
  have h2 := Nat.right_le_or.trans_lt h
  have w : (wAbs y).toNat < (wAbs x).toNat ∧ (wAbs x).toNat < 0x7f800000 := by omega
  have fx := (fin_iff_wAbs x).2 w.2
  have fy := (fin_iff_wAbs y).2 (w.1.trans w.2)
  exact ⟨fx, fy, (wAbs_cmp fy fx).2.2 w.1⟩

set_option maxRecDepth 8000 in
/-- The ends on finite `|y| < |x|`. -/
private theorem ker_ends {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (hlt : |F32.val y| < |F32.val x|) :
    let c := ker x y
    let d := ((sqF x - sqF y) - sqF c) + ((sqF x - (sqF x - sqF y)) - sqF y)
    EnclX (endsF c d).1 (endsF c d).2
      (cath (F32.val x) (F32.val y)) := by
  intro c d
  obtain ⟨gap, gP2, bP, hyx, a, b, ha, hb⟩ := sq_facts hx hy hlt
  obtain ⟨fP, vP⟩ := sqF_spec hx
  obtain ⟨fQ, vQ⟩ := sqF_spec hy
  obtain ⟨fs, vs, fsl, vsl⟩ := sl_exact fP fQ (vQ ▸ sq_nonneg _) (by rw [vP, vQ]; exact hyx)
    (vP ▸ bP) (vP ▸ gP2)
  rw [vP, vQ] at vs vsl
  obtain ⟨fc, vc⟩ := ker_spec hx hy hlt
  obtain ⟨fm, vm⟩ := sqF_spec fc
  have hN0 : 0 ≤ F32.val x ^ 2 - F32.val y ^ 2 := (two_zpow_pos _).le.trans gap
  have hS : (2 : ℝ) ^ (-149 : ℤ) ≤ cath (F32.val x) (F32.val y) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← zpow_natCast, ← zpow_mul, show (-149 : ℤ) * ((2 : ℕ) : ℤ) = -298 by norm_num]; exact gap
  have c0 : 0 < F32.val c := by
    have g : F32.OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := by
      simpa using F32.onGrid_of_int 1 (-149) (by norm_num) le_rfl
    refine lt_of_lt_of_le (two_zpow_pos (-149)) ?_
    rw [show F32.val c = _ from vc, ← F32.roundAt_of_onGrid g]
    exact Model.roundAt_mono F32.fmt hS
  have hSN : cath (F32.val x) (F32.val y) ^ 2 = F32.val x ^ 2 - F32.val y ^ 2 := Real.sq_sqrt hN0
  have S0 : 0 ≤ cath (F32.val x) (F32.val y) := (two_zpow_pos _).le.trans hS
  have e298 : (2 : ℝ) ^ (-298 : ℤ) = (2 * 2 ^ (-150 : ℤ)) * (2 * 2 ^ (-150 : ℤ)) := by
    norm_num [zpow_neg]
  have hab : cath (F32.val x) (F32.val y) ^ 2 = ((a ^ 2 - b ^ 2 : ℤ) : ℝ) * 2 ^ (-298 : ℤ) := by
    rw [hSN, ha, hb, e298]; push_cast; ring
  have ex := sub_sq_exact fc c0 vc.symm S0 hab fs (hSN.symm ▸ vs) fm vm
  -- `s − m` and `d` are finite
  have B : ((2 : ℝ) ^ (128 : ℤ)) ^ 2 + ((2 : ℝ) ^ (128 : ℤ)) ^ 2 ≤ 2 ^ (1023 : ℤ) := by
    have e : ((2 : ℝ) ^ (128 : ℤ)) ^ 2 + ((2 : ℝ) ^ (128 : ℤ)) ^ 2 = 2 ^ (257 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, ← two_mul]
      exact (zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0) 256).symm
    rw [e]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have mB : val (sqF c) ≤ ((2 : ℝ) ^ (128 : ℤ)) ^ 2 := vm.trans_le (sq_le fc)
  have m0 : 0 ≤ val (sqF c) := vm ▸ sq_nonneg _
  have NB : F32.val x ^ 2 - F32.val y ^ 2 ≤ ((2 : ℝ) ^ (128 : ℤ)) ^ 2 := by
    linarith only [sq_le hx, sq_nonneg (F32.val y)]
  have s0 : 0 ≤ val (sqF x - sqF y) := vs ▸ roundAt_nonneg hN0
  have sB : val (sqF x - sqF y) ≤ ((2 : ℝ) ^ (128 : ℤ)) ^ 2 := by
    have g : OnGrid (((2 : ℝ) ^ (128 : ℤ)) ^ 2) := by
      have : ((2 : ℝ) ^ (128 : ℤ)) ^ 2 = ((1 : ℤ) : ℝ) * 2 ^ (256 : ℤ) := by
        rw [← zpow_natCast, ← zpow_mul, Int.cast_one, one_mul]; rfl
      rw [this]; exact onGrid_of_int 1 256 (by norm_num) (by norm_num)
    rw [vs, ← roundAt_of_onGrid g]; exact Model.roundAt_mono fmt NB
  have f1 : Fin64 ((sqF x - sqF y) - sqF c) := sub_fin fs fm (by
    refine le_trans ?_ B
    rw [abs_le]; constructor <;> linarith only [s0, sB, m0, mB])
  have v1 : val ((sqF x - sqF y) - sqF c) = val (sqF x - sqF y) - val (sqF c) := by
    rw [sub_val f1, ex]
  have esum : val ((sqF x - sqF y) - sqF c) + val ((sqF x - (sqF x - sqF y)) - sqF y) =
      F32.val x ^ 2 - F32.val y ^ 2 - F32.val c ^ 2 := by
    rw [v1, vsl, vm]; ring
  have fd : Fin64 d := add_fin f1 fsl (by
    rw [esum, ← vm]
    refine le_trans ?_ B
    rw [abs_le]; constructor <;> linarith only [hN0, NB, m0, mB])
  have vd : val d = Model.roundAt fmt (F32.val x ^ 2 - F32.val y ^ 2 - F32.val c ^ 2) := by
    rw [show val d = _ from add_val fd, esum]
  -- `x² − y² − c²` is a multiple of `2^-298`, so it keeps its sign when rounded
  obtain ⟨j, hj⟩ := F32_onGrid_int (F32.onGrid_val fc)
  have ei : F32.val x ^ 2 - F32.val y ^ 2 - F32.val c ^ 2 =
      ((a ^ 2 - b ^ 2 - j ^ 2 : ℤ) : ℝ) * 2 ^ (-298 : ℤ) := by
    have e149 : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by norm_num [zpow_neg]
    rw [ha, hb, hj, e149, e298]; push_cast; ring
  have g298 : OnGrid ((2 : ℝ) ^ (-298 : ℤ)) := by
    simpa using onGrid_of_int 1 (-298) (by norm_num) (by norm_num)
  have p298 := two_zpow_pos (-298 : ℤ)
  have neg : F32.val x ^ 2 - F32.val y ^ 2 - F32.val c ^ 2 < 0 → val d < 0 := by
    intro h
    have i1 : ((a ^ 2 - b ^ 2 - j ^ 2 : ℤ) : ℝ) ≤ -1 := by
      have : a ^ 2 - b ^ 2 - j ^ 2 < 0 := by
        have := neg_of_mul_neg_left (ei ▸ h) p298.le
        exact_mod_cast this
      exact_mod_cast (show a ^ 2 - b ^ 2 - j ^ 2 ≤ -1 by omega)
    have le : F32.val x ^ 2 - F32.val y ^ 2 - F32.val c ^ 2 ≤ -2 ^ (-298 : ℤ) := by
      rw [ei]; exact (mul_le_mul_of_nonneg_right i1 p298.le).trans_eq (neg_one_mul _)
    have := Model.roundAt_mono fmt le
    rw [← vd, roundAt_of_onGrid (onGrid_neg g298)] at this
    linarith only [this, p298]
  have pos : 0 < F32.val x ^ 2 - F32.val y ^ 2 - F32.val c ^ 2 → 0 < val d := by
    intro h
    have i1 : (1 : ℝ) ≤ ((a ^ 2 - b ^ 2 - j ^ 2 : ℤ) : ℝ) := by
      have : 0 < a ^ 2 - b ^ 2 - j ^ 2 := by
        have := pos_of_mul_pos_left (ei ▸ h) p298.le
        exact_mod_cast this
      exact_mod_cast (show 1 ≤ a ^ 2 - b ^ 2 - j ^ 2 by omega)
    have le : 2 ^ (-298 : ℤ) ≤ F32.val x ^ 2 - F32.val y ^ 2 - F32.val c ^ 2 := by
      rw [ei]; exact le_mul_of_one_le_left p298.le i1
    have := Model.roundAt_mono fmt le
    rw [← vd, roundAt_of_onGrid g298] at this
    linarith only [this, p298]
  have zero : F32.val x ^ 2 - F32.val y ^ 2 - F32.val c ^ 2 = 0 → val d = 0 := by
    intro h
    rw [vd, h]; exact roundAt_of_onGrid (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))
  have dlt : val d < 0 ↔ F32.val x ^ 2 - F32.val y ^ 2 < F32.val c ^ 2 := by
    rcases lt_trichotomy (F32.val x ^ 2 - F32.val y ^ 2 - F32.val c ^ 2) 0 with h | h | h
    · exact iff_of_true (neg h) (by linarith only [h])
    · exact iff_of_false (zero h).not_lt (by linarith only [h])
    · exact iff_of_false (pos h).not_gt (by linarith only [h])
  have dgt : 0 < val d ↔ F32.val c ^ 2 < F32.val x ^ 2 - F32.val y ^ 2 := by
    rcases lt_trichotomy (F32.val x ^ 2 - F32.val y ^ 2 - F32.val c ^ 2) 0 with h | h | h
    · exact iff_of_false (neg h).not_gt (by linarith only [h])
    · exact iff_of_false (zero h).not_gt (by linarith only [h])
    · exact iff_of_true (pos h) (by linarith only [h])
  exact endsF_encl fc c0 vc.symm hS hSN fd dlt dgt

/-- **`cathetusf_in` encloses strictly**, and its ends are those of `cathetusf_cr` elsewhere. -/
theorem inF_spec : Spec32In inF := by
  have off : ∀ x y : Binary32, ¬ (F32.Fin32 x ∧ F32.Fin32 y ∧ |F32.val y| < |F32.val x|) →
      inF x y = (cathF x y, cathF x y) := by
    intro x y h
    unfold inF
    rw [ite_eq_right (fun c => h (test_fin (of_decide_eq_true c)))]
  have cr := cathF_spec
  have nan_fin : ∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ¬ F32.Fin32 x := by
    intro x h f
    have a := (fin_iff_wAbs x).1 f
    have b := nan_wAbs h
    omega
  have inf_fin : ∀ x : Binary32, Mathri.Hypot.IsInf32 x → ¬ F32.Fin32 x := by
    intro x h f
    have a := (fin_iff_wAbs x).1 f
    have b : (wAbs x).toNat = 0x7f800000 := by rw [(inf_iff_wAbs x).1 h]; rfl
    omega
  have ends : ∀ g : Binary32 → Binary32 → Binary32,
      (∀ x y, ¬ (F32.Fin32 x ∧ F32.Fin32 y ∧ |F32.val y| < |F32.val x|) → g x y = cathF x y) →
      Ends32 g := by
    intro g hg
    obtain ⟨-, e1, e2, e3, e4, e5⟩ := cr
    refine ⟨fun x y hx hy => ?_, fun x y hy => ?_, fun x y h => ?_, fun x y hx hy h => ?_,
      fun x y hx hy h => ?_⟩
    · rw [hg x y (fun c => inf_fin x hx c.1)]; exact e1 x y hx hy
    · rw [hg x y (fun c => inf_fin y hy c.2.1)]; exact e2 x y hy
    · rw [hg x y (fun c => h.elim (fun n => nan_fin x n c.1) (fun n => nan_fin y n c.2.1))]
      exact e3 x y h
    · rw [hg x y (fun c => lt_asymm h c.2.2)]; exact e4 x y hx hy h
    · rw [hg x y (fun c => h.not_gt c.2.2)]; exact e5 x y hx hy h
  refine ⟨fun x y hx hy hle => ?_, ends _ (fun x y h => by rw [off x y h]),
    ends _ (fun x y h => by rw [off x y h])⟩
  rcases lt_or_eq_of_le hle with h | h
  · have test : ((wAbs x - wAbs y - 1#32) ||| (wAbs x + 0x800000#32)).toNat <
        (0x80000000#32).toNat := by
      have w := (wAbs_cmp hy hx).1 h
      have fx := (fin_iff_wAbs x).1 hx
      have ex : (wAbs x + 0x800000#32).toNat = (wAbs x).toNat + 2 ^ 23 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have ed : (wAbs x - wAbs y - 1#32).toNat =
          ((2 ^ 32 - 1) + (((2 ^ 32 - (wAbs y).toNat) + (wAbs x).toNat) % 2 ^ 32)) % 2 ^ 32 := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub]; rfl
      rw [BitVec.toNat_or, ex, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
      exact Nat.or_lt_two_pow (by rw [ed]; omega) (by omega)
    unfold inF
    rw [ite_eq_left (decide_eq_true test)]
    exact ker_ends hx hy h
  · rw [off x y (fun c => h.not_lt c.2.2)]
    obtain ⟨e0, -⟩ := cathF_spec
    obtain ⟨f, v⟩ := e0 x y hx hy hle
    have z := (cathF_spec.2.2.2.2.2) x y hx hy h.symm
    have v0 : cath (F32.val x) (F32.val y) = 0 := by
      rw [cath, ← sq_abs (F32.val y), h, sq_abs, sub_self, Real.sqrt_zero]
    have c0 : F32.val (cathF x y) = 0 := by
      rw [v, v0]; exact F32.roundAt_of_onGrid F32.onGrid_zero
    have E := F32.enclX_self f
    rw [c0] at E
    rw [v0]; exact E

end Mathri.Special.Cathetus.F32
