/-
The step of the inverse in binary64: Taylor's polynomial of `(log I - log I(t))/g` from the slope `G`, `H = n - g`, `M = r·x·(1-x)` and `Sg = 1 - 2x`, the start
`d1F` by series reversion, the residual `resF` and the corrected step `dlF`. Their errors, from the bounds computed by the kernel.
-/
module

public import Mathri.Special.BetaincInv.F32.Sc
public import Mathri.Special.BetaincInv.Newton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

namespace St
def kH : ℕ := 0x3fe0000000000000
def k1 : ℕ := 0x3ff0000000000000
def k15 : ℕ := 0x3ff8000000000000
def k2 : ℕ := 0x4000000000000000
def k3 : ℕ := 0x4008000000000000
def k4 : ℕ := 0x4010000000000000
def k6 : ℕ := 0x4018000000000000
def k11 : ℕ := 0x4026000000000000
def k13 : ℕ := 0x402a000000000000
def i6 : ℕ := 0x3fc5555555555555
def i24 : ℕ := 0x3fa5555555555555
def i120 : ℕ := 0x3f81111111111111
end St
open St

def r3F (G H M : Binary64) : Binary64 := H * H - M - G * H
def h1F (G H M : Binary64) : Binary64 := -M - G * H
def r4F (G H M Sg : Binary64) : Binary64 := f64w k2 * H * h1F G H M - M * Sg - G * (H * H + h1F G H M) + H * r3F G H M
def r5F (G H M Sg : Binary64) : Binary64 :=
  ((-(G * G) * G * H + f64w k11 * (G * G) * (H * H)) - G * G * M) + (G * M * (f64w k13 * H + Sg) - f64w k11 * G * (H * H) * H) +
    (H * H * (H * H) - f64w k6 * (H * H) * M) + (M * (f64w k3 * M + f64w kH) - M * Sg * (f64w k4 * H + f64w k15 * Sg))
def a3F (G H M : Binary64) : Binary64 := r3F G H M * f64w i6

def d1F (U G H M : Binary64) : Binary64 :=
  U + U * U * (-(H * f64w kH) + (f64w k2 * (H * f64w kH * (H * f64w kH)) - a3F G H M) * U)
/-- `T(d) - u`. -/
def resF (U G H M Sg d : Binary64) : Binary64 :=
  (d - U) + d * d * ((H * f64w kH + a3F G H M * d) + d * d * (r4F G H M Sg * f64w i24 + r5F G H M Sg * f64w i120 * d))
def xwF (G H M d : Binary64) : Binary64 := d * (H + a3F G H M * f64w k3 * d)
/-- `F` the residual. -/
def dlF (F G H M d : Binary64) : Binary64 :=
  d - F * (f64w k1 - xwF G H M d + xwF G H M d * xwF G H M d)

/-! ## The formulas -/

namespace St
abbrev U : Ex := .v 0
abbrev G : Ex := .v 1
abbrev H : Ex := .v 2
abbrev M : Ex := .v 3
abbrev Sg : Ex := .v 4
abbrev d : Ex := .v 5
abbrev hh : Ex := .mul H (.c kH (1 / 2) 0)
def r3E : Ex := .sub (.sub (.mul H H) M) (.mul G H)
def h1E : Ex := .sub (.neg M) (.mul G H)
def r4E : Ex := .add (.sub (.sub (.mul (.mul (.c k2 2 0) H) h1E) (.mul M Sg)) (.mul G (.add (.mul H H) h1E))) (.mul H r3E)
def r5E : Ex :=
  .add (.add (.add (.sub (.add (.mul (.mul (.neg (.mul G G)) G) H) (.mul (.mul (.c k11 11 0) (.mul G G)) (.mul H H))) (.mul (.mul G G) M))
    (.sub (.mul (.mul G M) (.add (.mul (.c k13 13 0) H) Sg)) (.mul (.mul (.mul (.c k11 11 0) G) (.mul H H)) H)))
    (.sub (.mul (.mul H H) (.mul H H)) (.mul (.mul (.c k6 6 0) (.mul H H)) M)))
    (.sub (.mul M (.add (.mul (.c k3 3 0) M) (.c kH (1 / 2) 2))) (.mul (.mul M Sg) (.add (.mul (.c k4 4 0) H) (.mul (.c k15 (3 / 2) 0) Sg))))
def a3E : Ex := .mul r3E (.c i6 (1 / 6) 0)
def tE : Ex := .mul U (.add (.neg hh) (.mul (.sub (.mul (.c k2 2 0) (.mul hh hh)) a3E) U))
def d1E : Ex := .add U (.mul (.mul U U) (.add (.neg hh) (.mul (.sub (.mul (.c k2 2 0) (.mul hh hh)) a3E) U)))
def resE : Ex :=
  .add (.sub d U) (.mul (.mul d d) (.add (.add hh (.mul a3E d)) (.mul (.mul d d) (.add (.mul r4E (.c i24 (1 / 24) 0)) (.mul (.mul r5E (.c i120 (1 / 120) 0)) d)))))
def xwE : Ex := .mul d (.add H (.mul (.mul a3E (.c k3 3 0)) d))
def dlE : Ex := .sub d (.mul (.v 6) (.add (.sub (.c k1 1 0) xwE) (.mul xwE xwE)))

/-- The bounds in a scale `S ≤ S0`: `|U| ≤ υS`, `g ≤ γ/S`, `|h| ≤ η/S`, `m ≤ μ/S²`, `|d| ≤ ωS`. -/
def env (S0 υ γ η μ ω ρ : ℚ) : ℕ → Bn
  | 0 => ⟨1, υ, 0⟩
  | 1 => ⟨-1, γ, γ / 2 ^ 23⟩
  | 2 => ⟨-1, η, γ / 2 ^ 23 + (γ + η) / 2 ^ 48⟩
  | 3 => ⟨-2, μ, μ / 2 ^ 48⟩
  | 4 => ⟨-1, S0, S0 / 2 ^ 48⟩
  | 5 => ⟨1, ω, 0⟩
  | 6 => ⟨1, ρ, 0⟩
  | _ => ⟨0, 1, 1⟩
end St

/-- The inputs of the step in a scale. -/
structure StIn (S : ℝ) (S0 υ γ η μ : ℚ) (U G H M Sg : Binary64) (g h m s : ℝ) : Prop where
  sc : Scale S S0
  U : ScB S ⟨1, υ, 0⟩ U (val U)
  G : ScB S ⟨-1, γ, γ / 2 ^ 23⟩ G g
  H : ScB S ⟨-1, η, γ / 2 ^ 23 + (γ + η) / 2 ^ 48⟩ H h
  M : ScB S ⟨-2, μ, μ / 2 ^ 48⟩ M m
  Sg : ScB S ⟨-1, S0, S0 / 2 ^ 48⟩ Sg s

section
variable {S : ℝ} {S0 υ γ η μ ω ρ : ℚ} {U G H M Sg d F : Binary64} {g h m s : ℝ}

private theorem zero_sc : ScB S ⟨0, 1, 1⟩ (f64w 0) 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  refine ⟨f, by norm_num, ?_⟩
  change |val (ExecFloat.Binary.ofNatBits 0 : Binary64) - 0| ≤ _
  rw [v]; norm_num

private def rhoF (U G H M Sg d F : Binary64) : ℕ → Binary64
  | 0 => U | 1 => G | 2 => H | 3 => M | 4 => Sg | 5 => d | 6 => F | _ => f64w 0
private noncomputable def rhoR (u g h m s e r : ℝ) : ℕ → ℝ
  | 0 => u | 1 => g | 2 => h | 3 => m | 4 => s | 5 => e | 6 => r | _ => 0

private theorem vars (I : StIn S S0 υ γ η μ U G H M Sg g h m s) (hd : ScB S ⟨1, ω, 0⟩ d (val d)) (hF : ScB S ⟨1, ρ, 0⟩ F (val F)) :
    ∀ i, ScB S (env S0 υ γ η μ ω ρ i) (rhoF U G H M Sg d F i) (rhoR (val U) g h m s (val d) (val F) i)
  | 0 => I.U | 1 => I.G | 2 => I.H | 3 => I.M | 4 => I.Sg | 5 => hd | 6 => hF
  | _ + 7 => zero_sc

theorem d1_near (I : StIn S S0 υ γ η μ U G H M Sg g h m s) {B e : ℚ}
    (o : (d1E.ok S0 (env S0 υ γ η μ υ υ) && (d1E.bd S0 (env S0 υ γ η μ υ υ)).le 1 B e) = true) :
    ScB S ⟨1, B, e⟩ (d1F U G H M) (val U + val U * val U * (-(h * (1 / 2)) + (2 * (h * (1 / 2) * (h * (1 / 2))) - r3 g h m * (1 / 6)) * val U)) := by
  have := Ex.near I.sc (vars I I.U I.U) d1E o
  have e2 : d1E.R (rhoR (val U) g h m s (val U) (val U)) =
      val U + val U * val U * (-(h * (1 / 2)) + (2 * (h * (1 / 2) * (h * (1 / 2))) - r3 g h m * (1 / 6)) * val U) := by
    simp only [d1E, a3E, r3E, Ex.R, rhoR, r3]; push_cast; ring
  rw [e2] at this; exact this

/-- How far the reversion moves the start, relatively. -/
theorem t_near (I : StIn S S0 υ γ η μ U G H M Sg g h m s) {B e : ℚ}
    (o : (tE.ok S0 (env S0 υ γ η μ υ υ) && (tE.bd S0 (env S0 υ γ η μ υ υ)).le 0 B e) = true) :
    |val U * (-(h * (1 / 2)) + (2 * (h * (1 / 2) * (h * (1 / 2))) - r3 g h m * (1 / 6)) * val U)| ≤ B := by
  have := (Ex.near I.sc (vars I I.U I.U) tE o).2.1
  have e2 : tE.R (rhoR (val U) g h m s (val U) (val U)) =
      val U * (-(h * (1 / 2)) + (2 * (h * (1 / 2) * (h * (1 / 2))) - r3 g h m * (1 / 6)) * val U) := by
    simp only [tE, a3E, r3E, Ex.R, rhoR, r3]; push_cast; ring
  rw [e2] at this; simpa using this

theorem res_near (I : StIn S S0 υ γ η μ U G H M Sg g h m s) (hd : ScB S ⟨1, ω, 0⟩ d (val d)) {B e : ℚ}
    (o : (resE.ok S0 (env S0 υ γ η μ ω ω) && (resE.bd S0 (env S0 υ γ η μ ω ω)).le 1 B e) = true) :
    ScB S ⟨1, B, e⟩ (resF U G H M Sg d) (tay h (r3 g h m) (r4 g h m s) (r5 g h m s) (val d) - val U) := by
  have := Ex.near I.sc (vars I hd hd) resE o
  have e2 : resE.R (rhoR (val U) g h m s (val d) (val d)) = tay h (r3 g h m) (r4 g h m s) (r5 g h m s) (val d) - val U := by
    simp only [resE, a3E, r3E, r4E, h1E, r5E, Ex.R, rhoR, r3, r4, r5, tay]; push_cast; ring
  rw [e2] at this; exact this

theorem dl_near (I : StIn S S0 υ γ η μ U G H M Sg g h m s) (hd : ScB S ⟨1, ω, 0⟩ d (val d)) (hF : ScB S ⟨1, ρ, 0⟩ F (val F)) {B e : ℚ}
    (o : (dlE.ok S0 (env S0 υ γ η μ ω ρ) && (dlE.bd S0 (env S0 υ γ η μ ω ρ)).le 1 B e) = true) {w : ℝ} (hw : w = h * val d + r3 g h m * val d ^ 2 / 2) :
    ScB S ⟨1, B, e⟩ (dlF F G H M d) (val d - val F * (1 - w + w ^ 2)) := by
  have := Ex.near I.sc (vars I hd hF) dlE o
  have e2 : dlE.R (rhoR (val U) g h m s (val d) (val F)) = val d - val F * (1 - w + w ^ 2) := by
    rw [hw]; simp only [dlE, xwE, a3E, r3E, Ex.R, rhoR, r3]; push_cast; ring
  rw [e2] at this; exact this
end

end Mathri.Special.BetaincInv.F32
