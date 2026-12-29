/-
The accurate path of the binary64 `logaddexp` as a straight-line word program (`laAccIR`), proved to compute the
model `laV` of `Mathri.Special.Logaddexp.F64.Acc` from the words `I`, `A` and `e` (`laAccIR_eval`): the sign of
`V`, the two halves of the leading 64 bits of `|V|`, and their exponent `laK`.

The exponential is that of `pow`'s accurate path, with its tables, and a step of the series is `gHorSub`: C functions
that other accurate paths share.
-/
module

public import Mathri.Special.Logaddexp.F64.Acc
public import Mathri.Pow.F64.CR.LinAcc
public import Mathri.Special.IR.LinGadgets
public import Mathri.IR.LinHorner
public import Mathri.IR.LinInline
import all Mathri.IR.LinInline
public import Mathri.IR.LinNoFail
import all Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Special.Logaddexp.F64

open Mathri.IR Mathri.IR.Lin Mathri.Pow Mathri.Special.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2500

/-! ## The series -/

/-- `laH v (laC k n)` in 8 limbs. -/
def gLaH (v : List ℕ) : ℕ → ℕ → Gen (List ℕ)
  | _, 0 => constLimbs 0 8
  | k, 1 => constLimbs (2 ^ 256 / (k + 1).factorial) 8
  | k, n + 2 => do
      let h ⇐ gLaH v (k + 1) (n + 1)
      let k ⇐ constLimbs (2 ^ 256 / (k + 1).factorial) 8
      gHorSub 8 8 8 0 v h k

private theorem coef_lt {k : ℕ} (hk : 1 ≤ k) : 2 ^ 256 / (k + 1).factorial < 2 ^ 256 :=
  Nat.div_lt_self (by positivity) (by
    have := Nat.factorial_le (show 2 ≤ k + 1 by omega); rw [Nat.factorial_two] at this; omega)

private theorem prod_le {V H K : ℕ} (hV : V < 2 ^ 256) (hH : H ≤ K) : V * H / 2 ^ 256 ≤ K := by
  refine le_trans ?_ hH
  rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
  have := Nat.mul_le_mul_right H hV.le
  omega

private theorem gLaH_spec (ρ₀ : Env Γ₀) {v : List ℕ} {V : ℕ} (hV : V < 2 ^ 256) : ∀ (n k : ℕ), 1 ≤ k →
    Spec ρ₀ (gLaH v k n) (fun vs => LV vs v 8 V) (fun o vs => LV vs o 8 (laH V (laC k n)))
  | 0, k, _ => by
      unfold gLaH
      exact (gConst_spec ρ₀ (c := 0) (n := 8) (by norm_num)).conseq (fun _ _ => trivial) fun _ _ h => h
  | 1, k, hk => by
      unfold gLaH
      exact (gConst_spec ρ₀ (n := 8) (coef_lt hk)).conseq (fun _ _ => trivial) fun _ _ h => h.eq (by simp [laC, laH])
  | n + 2, k, hk => by
      unfold gLaH
      refine Spec.start fun vs0 hv => ?_
      refine Spec.gen_step (gLaH_spec ρ₀ hV (n + 1) (k + 1) (by omega)) (fun vs hx => hv.mono hx)
        fun h vs1 e1 hh => ?_
      refine Spec.gen_step (gConst_spec ρ₀ (n := 8) (coef_lt hk)) (fun _ _ => trivial) fun kw vs2 e2 hkw => ?_
      refine Spec.last (gHorSub_spec ρ₀ (nu := 8) (n := 8) (k := 8) (r := 0) (by norm_num) (by norm_num) (U := V) (prod_le hV ((laH_le V (k + 1) (n + 1)).trans
          (Nat.div_le_div_left (Nat.factorial_le (by omega)) (Nat.factorial_pos _)))))
        (fun vs hx => ⟨hv.mono (by ext_tac), hh.mono (by ext_tac), hkw.mono hx⟩) fun _ _ _ h => h

/-- `laQ` in 9 limbs. -/
def gLaQ (c : ℕ × ℕ × ℕ) (v : List ℕ) : Gen (List ℕ) := do
  let h ⇐ gLaH v 1 45
  let m ⇐ gMulShr c v h 8 0 9
  let k ⇐ constLimbs (2 ^ 256) 9
  let s ⇐ subLimbs c.1 c.2.1 k m
  return s.take 9

private theorem gLaQ_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {v : List ℕ} {V : ℕ} (hV : V < 2 ^ 256) :
    Spec ρ₀ (gLaQ c v) (fun vs => Cst vs c ∧ LV vs v 8 V) (fun o vs => LV vs o 9 (laQ V)) := by
  unfold gLaQ
  refine Spec.start fun vs0 ⟨hc, hv⟩ => ?_
  refine Spec.gen_step (gLaH_spec ρ₀ hV 45 1 le_rfl) (fun vs hx => hv.mono hx) fun h vs1 e1 hh => ?_
  have hle : V * laH V (laC 1 45) / 2 ^ 256 ≤ 2 ^ 256 :=
    prod_le hV ((laH_le V 1 45).trans (Nat.div_le_self _ _))
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (va := V) (by norm_num) 8 (r := 0) (by norm_num) 9
      (lt_of_le_of_lt hle (by norm_num)))
    (fun vs hx => ⟨hc.mono (by ext_tac), hv.mono (by ext_tac), hh.mono hx⟩) fun m vs2 e2 hm => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 256) (n := 9) (by norm_num)) (fun _ _ => trivial)
    fun k vs3 e3 hk => ?_
  refine Spec.gen_step (gSubL_spec ρ₀ (c := c) (n := 9))
    (fun vs hx => ⟨hc.mono (by ext_tac), hk.mono hx, hm.mono (by ext_tac)⟩) fun s vs4 e4 hs => ?_
  refine Spec.ret fun vs hx => ((LV.takeMod hs 9 (by norm_num)).mono hx).eq ?_
  have e : laQ V = 2 ^ 256 - V * laH V (laC 1 45) / 2 ^ 256 := by
    unfold laQ
    rw [show laC 0 46 = 2 ^ 256 :: laC 1 45 by rw [laC]; norm_num]
    rfl
  rw [e]
  norm_num only at hle ⊢
  omega

/-! ## The program -/

/-- The two 32-bit halves of a word. -/
def gHalves (c : ℕ × ℕ × ℕ) (w : ℕ) : Gen (List ℕ) := do
  let lo ⇐ Gen.emit (.and w c.1)
  let hi ⇐ Gen.emit (.shr w 32)
  return [lo, hi]

private theorem gHalves_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {w W : ℕ} (hW : W < 2 ^ 64) :
    Spec ρ₀ (gHalves c w) (fun vs => Cst vs c ∧ Has vs w (ow W)) (fun o vs => LV vs o 2 W) := by
  unfold gHalves
  refine Spec.start fun vs0 ⟨hc, hw⟩ => ?_
  refine Spec.emit_step (w := ow (W % 2 ^ 32))
    (fun vs hx => by rw [sem_and (hw.mono hx) (hc.1.mono hx), ow_and32 hW]) fun lo vs1 e1 hlo => ?_
  refine Spec.emit_step (w := ow (W / 2 ^ 32))
    (fun vs hx => by rw [sem_shr (hw.mono (by ext_tac)), ow_shr hW]) fun hi vs2 e2 hhi => ?_
  refine Spec.ret fun vs hx => ?_
  have h := (LV.single (hlo.mono (show Ext vs1 vs by ext_tac)) (Nat.mod_lt _ (by positivity))).append
    (LV.single (hhi.mono hx) (by omega))
  exact h.eq (by omega)

/-- `(sign, low half, high half, k)` from the words `I`, `A` and `e` on top of the context. -/
def gLaAcc (D : PAccData) : Gen (ℕ × List ℕ × ℕ) := do
  let c ⇐ gCst
  let i ⇐ Gen.emit (.inp 0)
  let a ⇐ Gen.emit (.inp 1)
  let e ⇐ Gen.emit (.inp 2)
  let il ⇐ Gen.noted "Tf = (2048 - i*2^-54/log(2))*2^256, i*2^-54 = -min(x, y)" (gHalves c i)
  let cl ⇐ constLimbs (D.C.getD 0 0) 10
  let t ⇐ gMulShr c il cl 2 22 9
  let kt ⇐ constLimbs (2048 * 2 ^ 256) 9
  let Tf ⇐ subLimbs c.1 c.2.1 kt t
  let R ⇐ Gen.noted "\ne^min(x, y) = 2^(ie - 2048)*(1 + R/2^256), ie = floor(Tf/2^256)"
    (gPExp c.1 D (Tf.take 9))
  let k909 ⇐ Gen.emit (.const (ow 909))
  let eb ⇐ Gen.emit (.add e k909)
  let s ⇐ Gen.emit (.sub (Tf.getD 8 0) eb)
  let p ⇐ gPow2 c s 2
  let P ⇐ Gen.noted "\nP = e^min(x, y) and B = 1 - e^max(x, y), both in units of 2^(e - 1331);" <|
      Gen.noted "v = -max(x, y)*2^256" <|
      gMulShr c (R.take 8 ++ [c.2.1]) p 2 0 8
  let al ⇐ gHalves c a
  let k800 ⇐ Gen.emit (.const (ow 800))
  let se ⇐ gSubW c e k800
  let pe ⇐ gPow2 c se 11
  let v ⇐ gMulShr c al pe 2 19 8
  let Q ⇐ gLaQ c v
  let B ⇐ gMulShr c al Q 2 0 8
  let d1 ⇐ Gen.noted "\n|P - B| = w*2^k, w of 64 bits" (subLimbs c.1 c.2.1 P B)
  let d2 ⇐ subLimbs c.1 c.2.1 B P
  let sg ⇐ Gen.emit (.xor (d1.getD 8 0) c.2.1)
  let m ⇐ selLimbs sg (d2.take 8) (d1.take 8)
  let lg ⇐ gLg256 c.2.2 m
  let k63 ⇐ Gen.emit (.const (ow 63))
  let k ⇐ gSubW c lg k63
  let w ⇐ gShrVar c m k 2
  return (sg, w, k)

/-- What the word program needs of the data. -/
structure AccLinOK (D : PAccData) : Prop where
  lin : paLinOK D = true
  c : D.C.getD 0 0 < 2 ^ 320

private theorem lin_parts {D : PAccData} (h : paLinOK D = true) :
    (∀ i < 64, D.A0.getD i 0 < 2 ^ 256) ∧ (∀ i < 64, D.A1.getD i 0 < 2 ^ 256) ∧ paHorELinOK D.E = true := by
  simp only [paLinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨fun i hi => (h.1.2 i hi).1, fun i hi => (h.1.2 i hi).2, h.2⟩

theorem laK_bits {n : ℕ} : n / 2 ^ laK n < 2 ^ 64 := by
  unfold laK
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  exact lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem diff_words {P B : ℕ} {V : ℤ} (hP : P < 2 ^ 253) (hB : B < 2 ^ 253) (hV : V = (P : ℤ) - B) :
    (P + 2 ^ (32 * 8) - B) / 2 ^ (32 * 8) % 2 ^ 32 = (if V < 0 then 0 else 1) ∧
      (¬ V < 0 → (P + 2 ^ (32 * 8) - B) % 2 ^ (32 * 8) = V.natAbs) ∧
      (V < 0 → (B + 2 ^ (32 * 8) - P) % 2 ^ (32 * 8) = V.natAbs) := by
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> omega
  · omega
  · omega

private theorem gLaAcc_spec (ρ₀ : Env Γ₀) {D : PAccData} (hL : AccLinOK D) {I A e : ℕ} {S a : ℝ}
    (h : AccOK D I A e S a) (hI : I < 2 ^ 64) (hA : A < 2 ^ 53) (i0 : ρ₀.word 0 = ow I) (i1 : ρ₀.word 1 = ow A)
    (i2 : ρ₀.word 2 = ow e) :
    Spec ρ₀ (gLaAcc D) (fun _ => True) (fun o vs => Has vs o.1 (ow (if decide (laV D I A e < 0) then 1 else 0)) ∧
      LV vs o.2.1 2 ((laV D I A e).natAbs / 2 ^ laK (laV D I A e).natAbs) ∧
      Has vs o.2.2 (ow (laK (laV D I A e).natAbs))) := by
  obtain ⟨hr, hoff, hie, hs, hn, hfix, hv, _⟩ := h
  obtain ⟨hA0, hA1, hE⟩ := lin_parts hL.lin
  have hTd : laOff (D.C.getD 0 0) I = 2048 * 2 ^ 256 - I * D.C.getD 0 0 / 2 ^ 86 := rfl
  have hNd : laN D I = 2 ^ 256 + paExp D (laOff (D.C.getD 0 0) I) := rfl
  have hSd : laS D I e = laOff (D.C.getD 0 0) I / 2 ^ 256 - (e + 909) := rfl
  have hFd : laFix A e = A * 2 ^ (e - 800) / 2 ^ 83 := rfl
  have hVd : laV D I A e = ((laN D I * 2 ^ laS D I e / 2 ^ 64 : ℕ) : ℤ) - ((A * laQ (laFix A e) / 2 ^ 64 : ℕ) : ℤ) := rfl
  have hT9 : laOff (D.C.getD 0 0) I ≤ 2048 * 2 ^ 256 := by omega
  have hT8 : laOff (D.C.getD 0 0) I / 2 ^ 256 ≤ 2048 := by omega
  have hP : laN D I * 2 ^ laS D I e / 2 ^ 64 < 2 ^ 253 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc _ < 2 ^ 257 * 2 ^ 60 := Nat.mul_lt_mul'' hn (Nat.pow_lt_pow_right (by norm_num) hs)
      _ = _ := by norm_num
  have hB : A * laQ (laFix A e) / 2 ^ 64 < 2 ^ 253 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc _ < 2 ^ 53 * 2 ^ 257 :=
          Nat.mul_lt_mul'' hA (lt_of_le_of_lt (laQ_le _) (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
      _ ≤ _ := by norm_num
  generalize laOff (D.C.getD 0 0) I = Toff at *
  generalize laN D I = N at *
  generalize laS D I e = s' at *
  generalize laFix A e = F at *
  generalize laV D I A e = V' at *
  unfold gLaAcc
  refine Spec.start fun vs0 _ => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (i := .inp 0) (w := ow I) (fun _ _ => i0) fun iw vs2 e2 hiw => ?_
  refine Spec.emit_step (i := .inp 1) (w := ow A) (fun _ _ => i1) fun aw vs3 e3 haw => ?_
  refine Spec.emit_step (i := .inp 2) (w := ow e) (fun _ _ => i2) fun ew vs4 e4 hew => ?_
  refine Spec.gen_step (gHalves_spec ρ₀ (c := c) hI) (fun vs hx => ⟨hc.mono (by ext_tac), hiw.mono (by ext_tac)⟩)
    fun il vs5 e5 hil => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (n := 10) hL.c) (fun _ _ => trivial) fun cl vs6 e6 hcl => ?_
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (va := I) (by norm_num) 2 (r := 22) (by norm_num) 9
      (lt_of_le_of_lt hoff (by norm_num)))
    (fun vs hx => ⟨hc.mono (by ext_tac), hil.mono (by ext_tac), hcl.mono hx⟩) fun t vs7 e7 ht => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2048 * 2 ^ 256) (n := 9) (by norm_num)) (fun _ _ => trivial)
    fun kt vs8 e8 hkt => ?_
  refine Spec.gen_step (gSubL_spec ρ₀ (c := c) (n := 9))
    (fun vs hx => ⟨hc.mono (by ext_tac), hkt.mono hx, ht.mono (by ext_tac)⟩) fun Tf vs9 e9 hTf => ?_
  have hTo : LV vs9 (Tf.take 9) 9 Toff := (LV.takeMod hTf 9 (by norm_num)).eq (by
    rw [hTd]; norm_num only at hoff ⊢; omega)
  refine Spec.gen_step (gPExp_spec ρ₀ (mask := c.1) (D := D) hA0 hA1 hE (Tf := Tf.take 9) hTo.2.1)
    (fun vs hx => ⟨hc.1.mono (by ext_tac), Limbs.mono hTo.1 hx⟩) fun R vs10 e10 ⟨hR1, hR2, hR3, _⟩ => ?_
  have hR : LV vs10 R 9 (paExp D Toff) := ⟨hR1, hR2, by rw [hR3, lval_mono hTo.1 e10, hTo.2.2]⟩
  have hNl : LV vs10 (R.take 8 ++ [c.2.1]) 9 N :=
    ((LV.takeMod hR 8 (by norm_num)).append (LV.single (hc.2.1.mono (by ext_tac)) (by norm_num))).eq (by
      rw [hNd, Nat.mod_eq_of_lt (by exact hr)]; ring)
  have h8 : Has vs9 (Tf.getD 8 0) (ow (Toff / 2 ^ 256)) := by
    have := hTo.limb (k := 8) (by norm_num)
    rw [show (Tf.take 9).getD 8 0 = Tf.getD 8 0 by simp [List.getD_eq_getElem?_getD],
      Nat.mod_eq_of_lt (by norm_num only at hT8 ⊢; omega)] at this
    exact this
  refine Spec.emit_step (w := ow 909) (fun _ _ => rfl) fun k909 vs11 e11 h909 => ?_
  refine Spec.emit_step (w := ow (e + 909))
    (fun vs hx => by rw [sem_add (hew.mono (by ext_tac)) (h909.mono hx), ow_add]) fun eb vs12 e12 heb => ?_
  refine Spec.emit_step (w := ow s')
    (fun vs hx => by
      rw [sem_sub (h8.mono (by ext_tac)) (heb.mono hx), ow_sub hie (by omega), ← hSd]) fun s vs13 e13 hs' => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := s) (S := s') (by omega) 2 (by norm_num))
    (fun vs hx => ⟨hc.mono (by ext_tac), hs'.mono hx⟩) fun p vs14 e14 hp => ?_
  have hp' := hp.eq (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (va := N) (vb := 2 ^ s') (by norm_num) 2 (r := 0) (by norm_num) 8
      (lt_trans hP (by norm_num)))
    (fun vs hx => ⟨hc.mono (by ext_tac), hNl.mono (by ext_tac), hp'.mono hx⟩) fun P vs15 e15 hPl => ?_
  refine Spec.gen_step (gHalves_spec ρ₀ (c := c) (W := A) (by omega))
    (fun vs hx => ⟨hc.mono (by ext_tac), haw.mono (by ext_tac)⟩) fun al vs16 e16 hal => ?_
  refine Spec.emit_step (w := ow 800) (fun _ _ => rfl) fun k800 vs17 e17 h800 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := e) (B := 800) (by omega) (by norm_num))
    (fun vs hx => ⟨hc.mono (by ext_tac), hew.mono (by ext_tac), h800.mono hx⟩) fun se vs18 e18 hse => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := se) (S := e - 800) (by omega) 11 (by norm_num))
    (fun vs hx => ⟨hc.mono (by ext_tac), hse.mono hx⟩) fun pe vs19 e19 hpe => ?_
  have hpe' := hpe.eq (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (va := A) (vb := 2 ^ (e - 800)) (by norm_num) 2 (r := 19)
      (by norm_num) 8 (by rw [hFd] at hfix; exact hfix))
    (fun vs hx => ⟨hc.mono (by ext_tac), hal.mono (by ext_tac), hpe'.mono hx⟩) fun v vs20 e20 hvl => ?_
  have hvl' : LV vs20 v 8 F := hvl.eq hFd.symm
  refine Spec.gen_step (gLaQ_spec ρ₀ (c := c) hfix) (fun vs hx => ⟨hc.mono (by ext_tac), hvl'.mono hx⟩)
    fun Q vs21 e21 hQ => ?_
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (va := A) (vb := laQ F) (by norm_num) 2 (r := 0) (by norm_num) 8
      (lt_trans hB (by norm_num)))
    (fun vs hx => ⟨hc.mono (by ext_tac), hal.mono (by ext_tac), hQ.mono hx⟩) fun B vs22 e22 hBl => ?_
  rw [show 32 * 2 + 0 = 64 by norm_num] at hPl hBl
  generalize N * 2 ^ s' / 2 ^ 64 = Pv at *
  generalize A * laQ F / 2 ^ 64 = Bv at *
  refine Spec.gen_step (gSubL_spec ρ₀ (c := c) (n := 8))
    (fun vs hx => ⟨hc.mono (by ext_tac), hPl.mono (by ext_tac), hBl.mono hx⟩) fun d1 vs23 e23 hd1 => ?_
  refine Spec.gen_step (gSubL_spec ρ₀ (c := c) (n := 8))
    (fun vs hx => ⟨hc.mono (by ext_tac), hBl.mono (by ext_tac), hPl.mono (by ext_tac)⟩) fun d2 vs24 e24 hd2 => ?_
  obtain ⟨g1, g2, g3⟩ := diff_words hP hB hVd
  have h18 : Has vs23 (d1.getD 8 0) (ow (if V' < 0 then 0 else 1)) := by
    have := hd1.limb (k := 8) (by norm_num); rwa [g1] at this
  refine Spec.emit_step (w := ow (if decide (V' < 0) then 1 else 0))
    (fun vs hx => by
      rw [sem_xor (h18.mono (by ext_tac)) (hc.2.1.mono (by ext_tac))]
      by_cases h0 : V' < 0 <;> simp [h0]) fun sg vs25 e25 hm1 => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := sg) (w := ow (if decide (V' < 0) then 1 else 0)) (n := 8))
    (fun vs hx => ⟨hm1.mono hx, (LV.takeMod hd2 8 (by norm_num)).mono (by ext_tac),
      (LV.takeMod hd1 8 (by norm_num)).mono (by ext_tac)⟩) fun m vs26 e26 hm => ?_
  have hm2 : LV vs26 m 8 V'.natAbs := hm.eq (by
    by_cases h0 : V' < 0
    · simp only [h0, decide_true, ↓reduceIte]
      rw [ite_eq_left (show 0 < (ow 1).toNat by decide)]; exact g3 h0
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (show ¬ 0 < (ow 0).toNat by decide)]; exact g2 h0)
  refine Spec.gen_step (gLg256_spec ρ₀ (zr := c.2.2) (A := V'.natAbs))
    (fun vs hx => ⟨(hc.mono (by ext_tac)).2.2, hm2.mono hx⟩) fun lg vs27 e27 hlg => ?_
  have hna : V'.natAbs < 2 ^ 254 := by
    rw [Int.abs_eq_natAbs] at hv; exact_mod_cast hv
  have hlgb : Nat.log2 V'.natAbs < 254 := by
    rcases Nat.eq_zero_or_pos V'.natAbs with h0 | h0
    · rw [h0]; norm_num [Nat.log2]
    · exact (Nat.log2_lt (by omega)).2 hna
  refine Spec.emit_step (w := ow 63) (fun _ _ => rfl) fun k63 vs28 e28 h63 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := Nat.log2 V'.natAbs) (B := 63) (by omega) (by norm_num))
    (fun vs hx => ⟨hc.mono (by ext_tac), hlg.mono (by ext_tac), h63.mono hx⟩) fun k vs29 e29 hk => ?_
  refine Spec.gen_step (gShrVar_spec ρ₀ (c := c) (X := m) (s := k) (S := laK V'.natAbs) (nx := 8)
      (V := V'.natAbs) (n := 2) (by unfold laK; omega) (by norm_num) (by norm_num) laK_bits)
    (fun vs hx => ⟨hc.mono (by ext_tac), hm2.mono (by ext_tac), hk.mono hx⟩) fun w vs30 e30 hw => ?_
  exact Spec.ret fun vs hx => ⟨hm1.mono (by ext_tac), hw.mono hx, hk.mono (by ext_tac)⟩

/-! ## MathriIR -/

/-- The sign word, the low and the high half of the leading 64 bits, and their exponent. -/
abbrev LaOut : Ty := .tup [.u64, .u64, .u64, .u64]

/-- **The accurate path** in MathriIR, on the words `I`, `A` and `e` on top of the context. -/
def laAccIR (D : PAccData) (Γ : List Ty) : Exp Γ LaOut :=
  let G := gLaAcc D 0
  compileT stdPol (fun Γ' m σ =>
      .tcons ((σ G.2.1).exp Γ' m) (.tcons ((σ (G.2.2.1.getD 0 0)).exp Γ' m)
        (.tcons ((σ (G.2.2.1.getD 1 0)).exp Γ' m) (.tcons ((σ G.2.2.2).exp Γ' m) .tnil)))) Γ G.1

theorem laAccIR_hasFail (D : PAccData) (Γ : List Ty) : (laAccIR D Γ).hasFail = false := by
  unfold laAccIR
  rw [compileT_eq]
  refine compileI_nf _ _ _ _ (fun Γ' m σ => ?_) _ _ _ _
  simp only [Exp.hasFail, WE.exp_nf, Bool.or_self]

/-- **The words of `laAccIR`.** -/
theorem laAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : PAccData} (hL : AccLinOK D) {Γ : List Ty}
    (ρ : Env Γ) {I A e : ℕ} {S a : ℝ} (h : AccOK D I A e S a) (hI : I < 2 ^ 64) (hA : A < 2 ^ 53)
    (i0 : ρ.word 0 = ow I) (i1 : ρ.word 1 = ow A) (i2 : ρ.word 2 = ow e) :
    (laAccIR D Γ).evalP pool ρ =
      (ow (if decide (laV D I A e < 0) then 1 else 0),
        (ow ((laV D I A e).natAbs / 2 ^ laK (laV D I A e).natAbs % 2 ^ 32),
          (ow ((laV D I A e).natAbs / 2 ^ laK (laV D I A e).natAbs / 2 ^ 32), (ow (laK (laV D I A e).natAbs), ())))) := by
  have hS := gLaAcc_spec ρ hL h hI hA i0 i1 i2 [] trivial
  have hw : (laV D I A e).natAbs / 2 ^ laK (laV D I A e).natAbs < 2 ^ 64 := laK_bits
  generalize laV D I A e = V at *
  unfold laAccIR
  rw [List.length_nil] at hS
  generalize gLaAcc D 0 = G0 at hS ⊢
  obtain ⟨ws, hrun, h1, h2, h3⟩ := hS
  rw [List.nil_append] at hrun h1 h2 h3
  have l0 := h2.limb (k := 0) (by norm_num)
  have l1 := h2.limb (k := 1) (by norm_num)
  dsimp only
  refine compileT_spec pool _ ρ (fun v : LaOut.denote => v = _) _ _ fun Γ' _ _ _ ρ' _ hr hi => ?_
  change (_, (_, (_, (_, ())))) = _
  rw [σ_eval pool hr hi, σ_eval pool hr hi, σ_eval pool hr hi, σ_eval pool hr hi, hrun, h1.2, l0.2, l1.2, h3.2]
  rw [Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one, Nat.mod_eq_of_lt (a := _ / 2 ^ 32) (by omega)]

end Mathri.Special.Logaddexp.F64
