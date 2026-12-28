/-
The step of Horner's scheme on long integers, `c ± ⌊u·h/2^s⌋`, as C functions that several families
share: `horner_add_…` and `horner_sub_…` (`gHorAdd`, `gHorSub`), `horner_subsat_…`, `0` for a negative
difference (`gHorSat`), and `horner_sel_…`, whose sign is an
argument (`gHorSel`). The name gives the bits of `u`, of `h` and the result, and `s`.
-/
module

public import Mathri.IR.LinCallW
public import Mathri.IR.LinLong

@[expose] public section

namespace Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The name of a step for `u` of `nu` limbs, `h` and `c` of `n`, the shift `32k + r`. -/
def horName (op : String) (nu n k r : ℕ) : String := s!"horner_{op}_{32 * nu}x{32 * n}_{32 * k + r}"

/-- `c + ⌊u·h/2^(32k + r)⌋` in the `n` limbs of `h` and `c`. -/
def gHorAdd (nu n k r : ℕ) (u h a : List ℕ) : Gen (List ℕ) :=
  gCallW (horName "add" nu n k r) .dontCare [("u", nu), ("h", n), ("c", n)] n
    (fun xs => Gen.noted s!"A step of Horner's scheme: c + floor(u*h / 2^{32 * k + r})" do
      let c ← gCst
      let p ⇐ gMulShr c (xs.getD 0 []) (xs.getD 1 []) k r n
      let t ⇐ gAdd c (xs.getD 2 []) p
      return t.take n)
    [u, h, a]

/-- `c - ⌊u·h/2^(32k + r)⌋` in the `n` limbs of `h` and `c`, where it is not negative. -/
def gHorSub (nu n k r : ℕ) (u h a : List ℕ) : Gen (List ℕ) :=
  gCallW (horName "sub" nu n k r) .dontCare [("u", nu), ("h", n), ("c", n)] n
    (fun xs => Gen.noted s!"A step of Horner's scheme: c - floor(u*h / 2^{32 * k + r})" do
      let c ← gCst
      let p ⇐ gMulShr c (xs.getD 0 []) (xs.getD 1 []) k r n
      let t ⇐ subLimbs c.1 c.2.1 (xs.getD 2 []) p
      return t.take n)
    [u, h, a]

/-- `c - ⌊u·h/2^(32k + r)⌋`, `0` if that is negative, in the `n` limbs of `h` and `c`. -/
def gHorSat (nu n k r : ℕ) (u h a : List ℕ) : Gen (List ℕ) :=
  gCallW (horName "subsat" nu n k r) .dontCare [("u", nu), ("h", n), ("c", n)] n
    (fun xs => Gen.noted s!"A step of Horner's scheme: c - floor(u*h / 2^{32 * k + r}), 0 if that is negative" do
      let c ← gCst
      let p ⇐ gMulShr c (xs.getD 0 []) (xs.getD 1 []) k r (n + 1)
      let t ⇐ gSubSat c (xs.getD 2 [] ++ List.replicate 1 c.2.2) p
      return t.take n)
    [u, h, a]

/-- `gHorAdd` if the word `neg` is not `0`, else `gHorSub`. -/
def gHorSel (nu n k r : ℕ) (neg : ℕ) (u h a : List ℕ) : Gen (List ℕ) :=
  gCallW (horName "sel" nu n k r) .dontCare [("neg", 1), ("u", nu), ("h", n), ("c", n)] n
    (fun xs => Gen.noted s!"A step of Horner's scheme: c + floor(u*h / 2^{32 * k + r}) if neg, else c - it" do
      let c ← gCst
      let p ⇐ gMulShr c (xs.getD 1 []) (xs.getD 2 []) k r n
      let s ⇐ gAdd c (xs.getD 3 []) p
      let t ⇐ subLimbs c.1 c.2.1 (xs.getD 3 []) p
      selLimbs ((xs.getD 0 []).getD 0 0) (s.take n) (t.take n))
    [[neg], u, h, a]

private theorem sub_take {vs0 vs : List (BitVec 64)} {t : List ℕ} {n a p : ℕ} (hv : Ext vs0 vs)
    (h1 : Limbs vs0 t) (h2 : t.length = n + 1) (h3 : lval vs0 t + p = a + 2 ^ (32 * n))
    (hp : p ≤ a) (ha : a < 2 ^ (32 * n)) : LV vs (t.take n) n (a - p) := by
  have hT : LV vs0 t (n + 1) (lval vs0 t) := ⟨h1, h2, rfl⟩
  refine ((hT.takeMod n (by omega)).mono hv).eq ?_
  rw [show lval vs0 t = (a - p) + 2 ^ (32 * n) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem gHorAdd_spec (ρ₀ : Env Γ₀) {nu n k r : ℕ} (hr : r ≤ 32) (hn : nu * n ≤ 2 ^ 20) {u h a : List ℕ}
    {U H A : ℕ} (hlt : A + U * H / 2 ^ (32 * k + r) < 2 ^ (32 * n)) :
    Spec ρ₀ (gHorAdd nu n k r u h a) (fun vs => LV vs u nu U ∧ LV vs h n H ∧ LV vs a n A)
      (fun o vs => LV vs o n (A + U * H / 2 ^ (32 * k + r))) := by
  refine (gCallW_spec ρ₀ [(nu, U), (n, H), (n, A)] rfl (fun xs => ?_) [u, h, a]).conseq
    (fun vs h => ⟨h.1, h.2.1, h.2.2, trivial⟩) fun _ _ h => h
  match xs with
  | [] | [_] | [_, _] => exact fun _ h => by simp [LVs] at h
  | _ :: _ :: _ :: _ :: _ => exact fun _ h => by simp [LVs] at h
  | [x, y, z] =>
    refine Spec.noted (Spec.start fun vs0 ⟨hx, hy, hz, _⟩ => ?_)
    dsimp only at hx hy hz
    refine Spec.gen_step (gCst_spec _) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gMulShr_spec _ (c := c) (a := x) (b := y) hn k hr n (by omega))
      (fun vs hv => ⟨hc.mono hv, hx.mono (e1.trans hv), hy.mono (e1.trans hv)⟩) fun p vs2 e2 hp => ?_
    refine Spec.gen_step (gAdd_spec _ (c := c)) (fun vs hv => ⟨hc.mono (e2.trans hv),
      hz.mono (e1.trans (e2.trans hv)), hp.mono hv⟩) fun t vs3 e3 ht => ?_
    exact Spec.ret fun vs hv => (ht.take n (by omega) hlt).mono hv

theorem gHorSub_spec (ρ₀ : Env Γ₀) {nu n k r : ℕ} (hr : r ≤ 32) (hn : nu * n ≤ 2 ^ 20) {u h a : List ℕ}
    {U H A : ℕ} (hle : U * H / 2 ^ (32 * k + r) ≤ A) :
    Spec ρ₀ (gHorSub nu n k r u h a) (fun vs => LV vs u nu U ∧ LV vs h n H ∧ LV vs a n A)
      (fun o vs => LV vs o n (A - U * H / 2 ^ (32 * k + r))) := by
  refine (gCallW_spec ρ₀ [(nu, U), (n, H), (n, A)] rfl (fun xs => ?_) [u, h, a]).conseq
    (fun vs h => ⟨h.1, h.2.1, h.2.2, trivial⟩) fun _ _ h => h
  match xs with
  | [] | [_] | [_, _] => exact fun _ h => by simp [LVs] at h
  | _ :: _ :: _ :: _ :: _ => exact fun _ h => by simp [LVs] at h
  | [x, y, z] =>
    refine Spec.noted (Spec.start fun vs0 ⟨hx, hy, hz, _⟩ => ?_)
    dsimp only at hx hy hz
    have hA := hz.lt
    refine Spec.gen_step (gCst_spec _) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gMulShr_spec _ (c := c) (a := x) (b := y) hn k hr n (by omega))
      (fun vs hv => ⟨hc.mono hv, hx.mono (e1.trans hv), hy.mono (e1.trans hv)⟩) fun p vs2 e2 hp => ?_
    have hz2 := hz.mono (e1.trans e2)
    refine Spec.gen_step (subLimbs_spec _ (mask := c.1) (one := c.2.1) z p (by rw [hz.2.1, hp.2.1]))
      (fun vs hv => ⟨hc.1.mono (e2.trans hv), hc.2.1.mono (e2.trans hv), Limbs.mono hz2.1 hv,
        Limbs.mono hp.1 hv⟩) fun t vs3 e3 ⟨h1, h2, h3⟩ => ?_
    rw [(hp.mono e3).2.2, (hz2.mono e3).2.2, hz.2.1] at h3
    exact Spec.ret fun vs hv => sub_take hv h1 (by rw [h2, hz.2.1]) h3 hle hA

theorem gHorSat_spec (ρ₀ : Env Γ₀) {nu n k r : ℕ} (hr : r ≤ 32) (hn : nu * n ≤ 2 ^ 20) {u h a : List ℕ}
    {U H A : ℕ} (hlt : U * H / 2 ^ (32 * k + r) < 2 ^ (32 * (n + 1))) :
    Spec ρ₀ (gHorSat nu n k r u h a) (fun vs => LV vs u nu U ∧ LV vs h n H ∧ LV vs a n A)
      (fun o vs => LV vs o n (A - U * H / 2 ^ (32 * k + r))) := by
  refine (gCallW_spec ρ₀ [(nu, U), (n, H), (n, A)] rfl (fun xs => ?_) [u, h, a]).conseq
    (fun vs h => ⟨h.1, h.2.1, h.2.2, trivial⟩) fun _ _ h => h
  match xs with
  | [] | [_] | [_, _] => exact fun _ h => by simp [LVs] at h
  | _ :: _ :: _ :: _ :: _ => exact fun _ h => by simp [LVs] at h
  | [x, y, z] =>
    refine Spec.noted (Spec.start fun vs0 ⟨hx, hy, hz, _⟩ => ?_)
    dsimp only at hx hy hz
    have hA := hz.lt
    refine Spec.gen_step (gCst_spec _) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gMulShr_spec _ (c := c) (a := x) (b := y) hn k hr (n + 1) hlt)
      (fun vs hv => ⟨hc.mono hv, hx.mono (e1.trans hv), hy.mono (e1.trans hv)⟩) fun p vs2 e2 hp => ?_
    refine Spec.gen_step (gSubSat_spec _ (c := c)) (fun vs hv => ⟨hc.mono (e2.trans hv),
      ((hz.mono e1).pad hc.2.2 1).mono (e2.trans hv), hp.mono hv⟩) fun t vs3 e3 ht => ?_
    exact Spec.ret fun vs hv => (ht.take n (by omega) (lt_of_le_of_lt (Nat.sub_le _ _) hA)).mono hv

/-- The step of `gHorSel` whatever its numbers, modulo `2^(32n)`. -/
theorem gHorSel_mod (ρ₀ : Env Γ₀) {nu n k r : ℕ} (hr : r ≤ 32) (hn : nu * n ≤ 2 ^ 20) {neg : ℕ}
    {u h a : List ℕ} {nb : Bool} {U H A : ℕ}
    (hlt : U * H / 2 ^ (32 * k + r) < 2 ^ (32 * n)) :
    Spec ρ₀ (gHorSel nu n k r neg u h a)
      (fun vs => Has vs neg (ow (if nb then 1 else 0)) ∧ LV vs u nu U ∧ LV vs h n H ∧ LV vs a n A)
      (fun o vs => LV vs o n ((if nb then A + U * H / 2 ^ (32 * k + r)
        else A + 2 ^ (32 * n) - U * H / 2 ^ (32 * k + r)) % 2 ^ (32 * n))) := by
  refine (gCallW_spec ρ₀ [(1, if nb then 1 else 0), (nu, U), (n, H), (n, A)] rfl (fun xs => ?_)
    [[neg], u, h, a]).conseq
    (fun vs h => ⟨LV.single h.1 (by split_ifs <;> norm_num), h.2.1, h.2.2.1, h.2.2.2, trivial⟩) fun _ _ h => h
  match xs with
  | [] | [_] | [_, _] | [_, _, _] => exact fun _ h => by simp [LVs] at h
  | _ :: _ :: _ :: _ :: _ :: _ => exact fun _ h => by simp [LVs] at h
  | [s, x, y, z] =>
    refine Spec.noted (Spec.start fun vs0 ⟨hs, hx, hy, hz, _⟩ => ?_)
    dsimp only at hs hx hy hz
    have hA := hz.lt
    have hs0 := hs.limb (k := 0) (by norm_num)
    refine Spec.gen_step (gCst_spec _) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gMulShr_spec _ (c := c) (a := x) (b := y) hn k hr n hlt)
      (fun vs hv => ⟨hc.mono hv, hx.mono (e1.trans hv), hy.mono (e1.trans hv)⟩) fun p vs2 e2 hp => ?_
    have hz2 := hz.mono (e1.trans e2)
    refine Spec.gen_step (gAdd_spec _ (c := c)) (fun vs hv => ⟨hc.mono (e2.trans hv),
      hz2.mono hv, hp.mono hv⟩) fun d vs3 e3 hd => ?_
    refine Spec.gen_step (subLimbs_spec _ (mask := c.1) (one := c.2.1) z p (by rw [hz.2.1, hp.2.1]))
      (fun vs hv => ⟨hc.1.mono (e2.trans (e3.trans hv)), hc.2.1.mono (e2.trans (e3.trans hv)),
        Limbs.mono hz2.1 (e3.trans hv), Limbs.mono hp.1 (e3.trans hv)⟩) fun t vs4 e4 ⟨h1, h2, h3⟩ => ?_
    rw [(hp.mono (e3.trans e4)).2.2, (hz2.mono (e3.trans e4)).2.2, hz.2.1] at h3
    have hT : LV vs4 t (n + 1) (lval vs4 t) := ⟨h1, by rw [h2, hz.2.1], rfl⟩
    refine Spec.last (gSel_spec _ (n := n)) (fun vs hv => ⟨hs0.mono (e1.trans (e2.trans (e3.trans (e4.trans hv)))),
      (hd.takeMod n (by omega)).mono (e4.trans hv), (hT.takeMod n (by omega)).mono hv⟩)
      fun o vs hv ho => ho.eq ?_
    have hw : (ow ((if nb then 1 else 0) / 2 ^ (32 * 0) % 2 ^ 32)).toNat = if nb then 1 else 0 := by
      cases nb <;> rfl
    rw [hw]
    cases nb with
    | true => rfl
    | false =>
      have e : lval vs4 t = A + 2 ^ (32 * n) - U * H / 2 ^ (32 * k + r) := by
        generalize U * H / 2 ^ (32 * k + r) = P at *
        omega
      rw [e]
      rfl

theorem gHorSel_spec (ρ₀ : Env Γ₀) {nu n k r : ℕ} (hr : r ≤ 32) (hn : nu * n ≤ 2 ^ 20) {neg : ℕ}
    {u h a : List ℕ} {nb : Bool} {U H A : ℕ}
    (hlt : A + U * H / 2 ^ (32 * k + r) < 2 ^ (32 * n))
    (hle : nb = false → U * H / 2 ^ (32 * k + r) ≤ A) :
    Spec ρ₀ (gHorSel nu n k r neg u h a)
      (fun vs => Has vs neg (ow (if nb then 1 else 0)) ∧ LV vs u nu U ∧ LV vs h n H ∧ LV vs a n A)
      (fun o vs => LV vs o n (if nb then A + U * H / 2 ^ (32 * k + r) else A - U * H / 2 ^ (32 * k + r))) := by
  refine (gHorSel_mod ρ₀ hr hn (by omega)).conseq (fun _ h => h) fun o vs h => h.eq ?_
  cases nb with
  | true => exact Nat.mod_eq_of_lt hlt
  | false =>
    have hp0 := hle rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize U * H / 2 ^ (32 * k + r) = P at *
    rw [show A + 2 ^ (32 * n) - P = (A - P) + 2 ^ (32 * n) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

end Mathri.IR.Lin
