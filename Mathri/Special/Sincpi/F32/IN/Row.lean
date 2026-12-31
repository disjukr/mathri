/-
`sincpif_in` on the row kernel of `sinpif`, with FMA (`rowInFn`). With `a = |x|`:

    2^-14 ≤ a < 2^16    the ends of `sinf_in` from the quotient of `Mathri.Special.Sincpi.F32.CR.srowFn`
    2^23 ≤ a ≤ ∞        [+0, +0]: an integer, or the limit
    otherwise           the program `g` (`Fn1I.cold`)

The quotient is within `2^-49` of `sincpi x`, relatively, the margin of `Mathri.TMD.sincpif_in_tmd`, whose listed
inputs are the exceptions; at an integer it is a zero, and so are both ends.
-/
module

public import Mathri.Special.Sincpi.F32.CR.Row
public import Mathri.Special.Sincpi.F32.IN.Fn
import Mathri.Special.Sincpi.F32.CR.Fn
import Mathri.Special.F32.WideCR
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.EndsX
import Mathri.F64.Class

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sincpi.F32.IN

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Ends32 endsW endsWIR endsW_eq absTailF absTailIR absTailIR_eval absExF wordOf
  hardWords inHardOK absTail_enclX exWordF exNone exWordF_look)
open Mathri.TMD (sincpiM sincpiInB SincpiInTMD)

/-- The model of the program, `g` its slow path. -/
def rowInF (g : Binary32 → Binary32 × Binary32) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Ends32 :=
  if ((wordOf x &&& 0x7fffffff#32) - 0x38800000#32).toNat < (0x0f000000#32).toNat then
    absTailF false ex (wordOf x) (wordOf x &&& 0x7fffffff#32) (CR.quotA (ExecFloat.Binary.abs x))
  else if ((wordOf x &&& 0x7fffffff#32) - 0x4b000000#32).toNat < (0x34800001#32).toNat then
    endsW 0#32 0#32
  else ((g x).1, (g x).2, ())

/-- The program. -/
def rowInFn (name cold : String) (g : Fn1I) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) : Fn1I :=
  ⟨name,
    .note (.rem "Fast path: 2^-14 <= |x| < 2^16, sin(pi*|x|) by the row kernel of sinpif, over pi*|x|.") <|
    -- [ux, x]
    .let_ "ux" (.bits (v# 0))
    -- [ax, ux, x]
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.expect (.ult (.isub (v# 0) (.word 0x38800000#32)) (.word 0x0f000000#32)) true)
      (.let_ "v" (.let_ "a" (.abs (v# 2)) CR.quotIR) (absTailIR false H ex))
    (.note (.rem "[+0, +0] from 2^23 (integers) to infinity; else the cold call.") <|
     .ite (.ult (.isub (v# 0) (.word 0x4b000000#32)) (.word 0x34800001#32)) (endsWIR 0#32 0#32)
      (g.cold cold (v# 2)))))⟩

theorem rowInFn_run (name cold : String) (g : Fn1I) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (rowInFn name cold g ex H).run x =
      ((rowInF g.run ex x).1, (rowInF g.run ex x).2.1) := by
  unfold Fn1I.run rowInFn rowInF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, absTailIR_eval, CR.quotIR_eval, Fn1I.cold_eval,
    endsWIR]
  unfold wordOf endsW
  split_ifs <;> rfl

/-- The listed inputs do not give a zero, so that no integer is among them. -/
def noZeroRow (hard : List (ℕ × ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.toNatBits (CR.quotA (ExecFloat.Binary.ofNatBits p.1)) % 2 ^ 63 != 0

/-- The facts on the quotient that `absTail_enclX` needs, as `Mathri.F32.wideMain`. -/
theorem sincpiMain {v : Binary64} {F : ℝ} (kf : Fin64 v) (kb : |F64.val v - F| ≤ sincpiM * |F|)
    (hF : |F| ≤ 1) (hF0 : F ≠ 0)
    (hp : ∀ y : Binary32, F32.Fin32 y → |F32.val y - F| ≤ sincpiInB F → F32.val y = F) :
    Fin64 v ∧ F32.Fin32 (rndF v) ∧ F32.val (rndF v) = Model.roundAt F32.fmt (F64.val v) ∧
      |F64.val v - F| ≤ sincpiInB F ∧ (F64.val v = 0 ∨ F32.val (rndF v) ≠ 0) := by
  have h1 := abs_sub_abs_le_abs_sub (F64.val v) F
  have m0 : 0 ≤ sincpiM := by norm_num [sincpiM]
  have m1 : sincpiM ≤ 1 := by norm_num [sincpiM]
  have hm : sincpiM * |F| ≤ 1 := by
    have := mul_le_mul m1 hF (abs_nonneg F) zero_le_one
    rwa [one_mul] at this
  obtain ⟨rf, rv⟩ := rnd_spec_max kf (by
    rw [F32.posMax_eq]
    exact le_trans (by linarith only [h1, kb, hm, hF] : _ ≤ (2 : ℝ)) (by norm_num))
  have hB : sincpiM * |F| ≤ sincpiInB F := by
    unfold sincpiInB; have : (0 : ℝ) < 1 / 2 ^ 150 := by positivity
    linarith only [this]
  refine ⟨kf, rf, rv, kb.trans hB, .inr (rv ▸ F32.rn_ne_zero ?_)⟩
  by_contra hz
  rw [not_lt] at hz
  obtain ⟨h0f, h0v⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  apply hF0
  have := hp _ h0f (by
    rw [h0v, Rat.cast_zero, zero_sub, abs_neg]
    have e : (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 150 := by norm_num
    have := abs_sub_abs_le_abs_sub F (F64.val v)
    rw [abs_sub_comm] at this
    rw [e] at hz
    unfold sincpiInB
    linarith only [this, hz, kb])
  rw [h0v, Rat.cast_zero] at this
  exact this.symm

private theorem zero_ends : endsW 0#32 0#32 = (F32.zero32, F32.zero32, ()) := by decide +kernel

/-- **The strict enclosure of `sincpi x`** on finite inputs. -/
theorem rowIn_enclX {g : Binary32 → Binary32 × Binary32} (hg : SincpiSpec32In g)
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : SincpiInTMD sincpiR inDom hard) (hz : noZeroRow hard = true)
    (hhard : inHardOK false (rowInF g ex) hard = true) {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (rowInF g ex x).1 (rowInF g ex x).2.1 (sincpiR (F32.val x)) := by
  have hax := F32.ax_toNat x
  by_cases h1 : ((wordOf x &&& 0x7fffffff#32) - 0x38800000#32).toNat < (0x0f000000#32).toNat
  swap
  · by_cases h2 : ((wordOf x &&& 0x7fffffff#32) - 0x4b000000#32).toNat < (0x34800001#32).toNat
    · have e : rowInF g ex x = (F32.zero32, F32.zero32, ()) := by
        unfold rowInF
        rw [ite_eq_right h1, ite_eq_left h2, zero_ends]
      obtain ⟨n, n0, hn⟩ := CR.big_int hx h2
      have z0 : F32.Fin32 F32.zero32 ∧ F32.val F32.zero32 = 0 :=
        F32.zero_of_magword (by decide +kernel)
      rw [e, CR.sincpiR_int n0 hn]
      have := F32.enclX_self z0.1
      rwa [z0.2] at this
    · have e : rowInF g ex x = ((g x).1, (g x).2, ()) := by
        unfold rowInF
        rw [ite_eq_right h1, ite_eq_right h2]
      rw [e]
      exact hg.1 x hx
  have hG : rowInF g ex x = absTailF false ex (wordOf x) (wordOf x &&& 0x7fffffff#32)
      (CR.quotA (ExecFloat.Binary.abs x)) := by
    unfold rowInF
    rw [ite_eq_left h1]
  have hword : 0x38800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x47800000 := by
    have h := h1
    rw [BitVec.toNat_sub, hax, show (0x38800000#32).toNat = 0x38800000 from rfl,
      show (0x0f000000#32).toNat = 0x0f000000 from rfl] at h
    omega
  have h14 : 1 / 2 ^ 14 ≤ |F32.val x| := (CR.side hx).2 (by omega)
  have h16 : |F32.val x| < 65536 := by
    have := (F32.word_cmp32 hx (c := 0x47800000) (by norm_num)).1 hword.2
    rwa [show F32.wordAbs32 0x47800000 = 65536 by rw [F32.wordAbs32]; norm_num] at this
  have fa := F32.abs_fin hx
  have va := F32.val_abs hx
  have a0 : 0 < F32.val (ExecFloat.Binary.abs x) := by
    rw [va]; exact lt_of_lt_of_le (by positivity) h14
  have a16 : F32.val (ExecFloat.Binary.abs x) < 65536 := by rw [va]; exact h16
  by_cases hn : ∃ n : ℤ, F32.val x = n
  · -- an integer: no exception, and two zeros
    have hn' : ∃ n : ℤ, F32.val (ExecFloat.Binary.abs x) = n := by
      obtain ⟨n, hn⟩ := hn
      exact ⟨|n|, by rw [va, hn]; push_cast; rfl⟩
    obtain ⟨n', hn'⟩ := hn'
    obtain ⟨kf, v0⟩ := CR.quot_int fa a0 a16 hn'
    have F0 : sincpiR (F32.val x) = 0 := by
      obtain ⟨n, hn⟩ := hn
      refine CR.sincpiR_int (n := n) ?_ hn
      rintro rfl
      rw [hn, Int.cast_zero, abs_zero] at h14
      norm_num at h14
    have hskip : exWordF ex (wordOf x &&& 0x7fffffff#32) = exNone := by
      rw [exWordF_look, exLook_none]
      · rfl
      · intro p hp he
        have h2 := List.all_eq_true.1 hex p hp
        rw [he, hax, Option.isSome_iff_exists] at h2
        obtain ⟨y, hy⟩ := h2
        have h3 := List.all_eq_true.1 hz _ (mem_of_lookup3 hy)
        rw [← F32.toNatBits_abs32, ExecFloat.Binary.ofNatBits_toNatBits, bne_iff_ne] at h3
        exact (val_word_sign _ kf).2.2.1 h3 v0
    obtain ⟨z, hz1, hz2, hz3⟩ := tail_zero kf v0
    have : rowInF g ex x = (z, z, ()) := by
      rw [hG]
      unfold absTailF absExF
      rw [hskip, ite_eq_left rfl, ite_self, hz1]
    rw [this, F0, ← hz3]
    exact F32.enclX_self hz2
  have hn' : ∀ n : ℤ, F32.val x ≠ n := fun n e => hn ⟨n, e⟩
  have hna : ∀ n : ℤ, F32.val (ExecFloat.Binary.abs x) ≠ n := fun n e => by
    rw [va] at e
    rcases abs_choice (F32.val x) with h' | h' <;> rw [h'] at e
    · exact hn' n e
    · exact hn' (-n) (by push_cast; linarith only [e])
  have hws := CR.word_small hx hn'
  refine absTail_enclX (F := sincpiR) (B := fun t => sincpiInB (sincpiR t))
    (fun t => by simp [CR.sincpiR_neg]) (fun t => by simp [sincpiInB, CR.sincpiR_neg])
    hx (v := CR.quotA (ExecFloat.Binary.abs x)) hG
    (htmd _ fa ⟨by rw [F32.toNatBits_abs32]; omega, by rw [F32.toNatBits_abs32]; omega,
      fun n e => hna n (by rwa [ExecFloat.Binary.ofNatBits_toNatBits] at e)⟩) (fun hp => ?_) hw hex hhard
  obtain ⟨kf, v0, -, kb⟩ := CR.quot_close fa a0 a16 hna
  have kb' := kb (by rw [va]; exact h14)
  rw [va, CR.sincpiR_abs] at kb'
  rw [va, CR.sincpiR_abs] at v0
  exact sincpiMain kf kb' (CR.le_one _) v0 hp

/-- **`sincpif_in`** on the row kernel, `g` its slow path. -/
theorem rowInFn_spec {g : Fn1I} (hg : SincpiSpec32In g.run) (name cold : String)
    {ex : List (BitVec 32 × BitVec 32)} {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : SincpiInTMD sincpiR inDom hard) (hz : noZeroRow hard = true)
    (hhard : inHardOK false (rowInF g.run ex) hard = true) :
    SincpiSpec32In (rowInFn name cold g ex H).run := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [rowInFn_run]; exact rowIn_enclX hg hw hex htmd hz hhard hx
  · rw [rowInFn_run]; unfold rowInF
    rw [show wordOf F32.inf32 &&& 0x7fffffff#32 = 0x7f800000#32 by decide,
      ite_eq_right (by decide), ite_eq_left (by decide), zero_ends]
  · rw [rowInFn_run]; unfold rowInF
    rw [show wordOf F32.ninf32 &&& 0x7fffffff#32 = 0x7f800000#32 by decide,
      ite_eq_right (by decide), ite_eq_left (by decide), zero_ends]
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    have hb : (wordOf x &&& 0x7fffffff#32).toNat < 2 ^ 31 := by
      rw [F32.ax_toNat]; exact Nat.mod_lt _ (by norm_num)
    rw [rowInFn_run]; unfold rowInF
    rw [ite_eq_right (by
        rw [BitVec.toNat_sub, show (0x38800000#32).toNat = 0x38800000 from rfl,
          show (0x0f000000#32).toNat = 0x0f000000 from rfl]; omega),
      ite_eq_right (by
        rw [BitVec.toNat_sub, show (0x4b000000#32).toNat = 0x4b000000 from rfl,
          show (0x34800001#32).toNat = 0x34800001 from rfl]; omega)]
    exact hg.2.2.2 x hx

end Mathri.Special.Sincpi.F32.IN
