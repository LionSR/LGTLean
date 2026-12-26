/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PenaltyOperator
import LGTLean.Models.YangMills.PlaquettePotential
import LGTLean.Reduction.TwistedPartition

/-!
# The law of the Polyakov loops and the free energy of static charges

For the pure gauge theory of a compact group `G` of `N × N` matrices on a finite lattice, without a
cutoff, with

`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`,

at the temperature `T = 1/β₀`, the partition function on all states, with a gauge transformation
`Γ(g)`, `g : V → G`, inserted is

`Z(g) = Tr (e^{-H/T} Γ(g))` (`LGT.YangMills.loopPartition`).

Its integral over `g` is the partition function on the gauge-invariant states, and

`Z_{xy} = ∫ tr D(g_x) (tr D(g_y))* Z(g) dg`, `F(x, y) = -T log (Z_{xy} / Z)`

are the partition function and the free energy with a static charge in the defining representation
at one of the vertices `x` and `y` and one in the conjugate representation at the other
(`LGT.YangMills.staticPartition`, `LGT.YangMills.staticFreeEnergy`). Here these are the definitions;
that they are the partition functions on the gauge-invariant states, without and with the static
charges, is the integral of `Γ(g)` over the group and is not proved in this file.

`Z(g)` does not depend on the eigenvectors in its definition (`LGT.YangMills.loopPartition_eq`).
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E P η η' : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype P]

/-- **The gauge transformation `g`** on the square-summable functions of the configurations of the
links. -/
def linksGaugeL2 (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E) (g : V → G) :
    ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
  extendL2 (configBasis b V E) ((system Λ (noMatter V D)).gauge g : Module.End ℂ _)

/-- **The partition function with the Polyakov loops** `g`, `Z(g) = Tr (e^{-β₀ H} Γ(g))`, for
eigenvectors `ψ_k` of `H` with the energies `λ_k`. -/
def loopPartition (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E) (β₀ : ℝ)
    (ψ : η → ConfigL2 E κ) (lam : η → ℝ) (g : V → G) : ℂ :=
  twistedPartition β₀ ψ lam (linksGaugeL2 b Λ g)

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G]

/-- **The partition function with static charges** in the defining representation at `x` and in the
conjugate one at `y`. -/
def staticPartition (μ : Measure G) (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E) (β₀ : ℝ)
    (ψ : η → ConfigL2 E κ) (lam : η → ℝ) (x y : V) : ℂ :=
  ∫ g, (D (g x)).trace * star (D (g y)).trace * loopPartition b Λ β₀ ψ lam g
    ∂Measure.pi fun _ : V ↦ μ

/-- **The free energy of static charges**, `F(x, y) = -T log (Z_{xy} / Z)`, `T = 1/β₀`. -/
def staticFreeEnergy (μ : Measure G) (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E) (β₀ : ℝ)
    (ψ : η → ConfigL2 E κ) (lam : η → ℝ) (x y : V) : ℝ :=
  -(1 / β₀) * Real.log ((staticPartition μ b Λ β₀ ψ lam x y).re /
    (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).re)

variable {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **The Gibbs state of the pure gauge theory on all states**, without the Gauss law: a complete
orthonormal family of eigenvectors of
`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)` with a finite partition function. -/
structure IsPureThermal (hb : IsLinkBasis μ hD hU T b ev o c) (Λ : Lattice V E)
    (plaq : P → Σ x : V, Λ.Path x x) (a : E → ℝ) (β : P → ℂ) (β₀ : ℝ) (ψ : η → ConfigL2 E κ)
    (lam p : η → ℝ) (z : ℝ) : Prop where
  thermal : IsThermalFamily (fun k ↦ ∑ e, a e * ev (k e))
    (∑ i, hb.magneticOperator (β i) (plaq i).2.steps) β₀ ψ lam p z
  complete : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)

/-- **`Z(g)` does not depend on the eigenvectors.** -/
theorem loopPartition_eq (hb : IsLinkBasis μ hD hU T b ev o c) {Λ : Lattice V E}
    {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} {β : P → ℂ} {β₀ : ℝ} {ψ : η → ConfigL2 E κ}
    {lam p : η → ℝ} {z : ℝ} {ψ' : η' → ConfigL2 E κ} {lam' p' : η' → ℝ} {z' : ℝ}
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (h' : IsPureThermal hb Λ plaq a β β₀ ψ' lam' p' z')
    (g : V → G) :
    loopPartition b Λ β₀ ψ lam g = loopPartition b Λ β₀ ψ' lam' g :=
  h.thermal.twistedPartition_eq h'.thermal
    (isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _) h.complete h'.complete _

end YangMills

end LGT
