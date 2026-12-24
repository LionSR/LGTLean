/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.ChargedScalar.QuarticDynamics
import LGTLean.Models.ChargedScalar.QuarticSpectrum

/-!
# The Hamiltonian of a charged scalar field with a Higgs potential

The Hamiltonian of `LGTLean/Models/ChargedScalar/Quartic.lean` written in the field `φ = a + b†` and
its momentum `π = i (a† - b)`:

`H = Σ_e f_e(E_e) + Σ_v (κ_v π†_v π_v + M_v φ†_v φ_v + λ_v (φ†_v φ_v)²) + Σ_p (β_p W_p + h.c.)
  + Σ_e (t_e φ†_{src e} U_e φ_{dst e} + h.c.)`

(`LGT.ChargedScalar.higgsHamiltonian`, `LGT.ChargedScalar.higgsHamiltonian_eq_sum`). It is
essentially self-adjoint (`LGT.ChargedScalar.isSelfAdjoint_closure_higgsHamiltonian`) if the
electric energies are bounded from below, `κ_v ≥ 0`, `λ_v ≥ 0`, and `M_v ≥ Σ |t_e|`, with the sum
over the links at `v`, for the vertices with `λ_v = 0`. So for `λ_v > 0` the coefficient `M_v` of
the mass term may have either sign. If moreover the electric energies have finite level sets,
`κ_v > 0`, and `M_v > Σ |t_e|` where `λ_v = 0`, then the spectrum is discrete, and there is
a ground state in the physical Hilbert space (`LGT.ChargedScalar.exists_groundState_higgsHamiltonian`).

**The case of `U(1)`** (`LGT.ChargedScalar.higgsHamiltonianU1`): with `f(l) = l²`, `κ = x`,
`M = μ + 2 x` and `t = -x` the Hamiltonian is

`Σ_e E_e² + Σ_v (x π†_v π_v + (μ + 2 x) φ†_v φ_v + λ (φ†_v φ_v)²) + Σ_p (β_p W_p + h.c.)
  - x Σ_e (φ†_{src e} U_e φ_{dst e} + h.c.)`.

For `λ = 0`, `μ = (m/q)²`, a chain and no magnetic terms it is the Hamiltonian of a scalar field of
mass `m` and charge `q` of Chanda, Zakrzewski, Lewenstein and Tagliacozzo, arXiv:1909.12657v3,
`supple_bsm_jz.tex`: `eq:Hamil3` (lines 69–74), which is the discretized Hamiltonian of lines 57–61
times `2 / (a q²)`, with `x = 1 / (a q)²`. Its fields have an additional factor `1 / √2`. The
variable `U_e` here is `U†_j` of the source. The term `2 x φ†φ` comes from the second difference of the field
on a chain, in which every vertex has two neighbours; on another lattice it can be absorbed in `μ`,
or in the general `M_v`. The quartic term, a negative `μ`, the magnetic terms and the theorems are
not from this source.

For `λ > 0`, `x ≥ 0` and every real `μ`, also a negative one, as in the potential
`μ |φ|² + λ |φ|⁴` of the Higgs mechanism, the closure is self-adjoint
(`LGT.ChargedScalar.isSelfAdjoint_closure_higgsHamiltonianU1`), and for `x > 0` there is a ground
state in the physical Hilbert space (`LGT.ChargedScalar.exists_groundState_higgsHamiltonianU1`).
For the unique time evolution, its action on the sectors and the removal of truncations apply the
theorems of `LGTLean/Models/ChargedScalar/QuarticDynamics.lean` to
`LGT.ChargedScalar.isSemibounded_higgsU1`.

The lattice is finite and has no links from a vertex to itself. Nothing is proved about a broken or
unbroken phase, about the gap, or about large lattices.
-/

open scoped lp InnerProductSpace
open ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open AbelianFlux Boson PureFlux BoseMatter

section General

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  (f : E → F → ℝ) (κ M : V → ℝ) (t : E → ℂ) (lam : V → ℝ)

/-- **The Hamiltonian with kinetic energies `κ_v π†_v π_v`, mass terms `M_v φ†_v φ_v` and quartic
terms `λ_v (φ†_v φ_v)²`**: the case `W_v(m, n) = (κ_v + M_v) (m + n + 1)`, `r_v = M_v - κ_v` of
`LGT.ChargedScalar.quarticHamiltonian`. -/
abbrev higgsHamiltonian : Module.End ℂ (StateSpace Bool F V E) :=
  quarticHamiltonian χ u hc Λ s plaq β f (fun v m n ↦ (κ v + M v) * (m + n + 1))
    (fun v ↦ M v - κ v) t lam

/-- **The Hamiltonian in the field and its momentum.** -/
theorem higgsHamiltonian_eq_sum :
    higgsHamiltonian χ u hc Λ s plaq β f κ M t lam =
      ∑ e, (system χ u hc Λ s).linkEmb e (fluxOperator fun l ↦ (f e l : ℂ)) +
      ∑ v, (system χ u hc Λ s).matterEmb v ((κ v : ℂ) • momentumDensity + (M v : ℂ) • density +
        (lam v : ℂ) • density ^ 2) +
      ∑ p, (β p • (system χ u hc Λ s).wilsonLoop (plaq p).2 +
        star (β p) • (system χ u hc Λ s).wilsonLoop (plaq p).2.reverse) +
      ∑ e, (t e • ((system χ u hc Λ s).matterEmb (Λ.src e) (∑ σ, create σ) *
          ((system χ u hc Λ s).linkEmb e (shift u true) *
            (system χ u hc Λ s).matterEmb (Λ.dst e) (∑ σ, destroy σ))) +
        star (t e) • ((system χ u hc Λ s).matterEmb (Λ.dst e) (∑ σ, create σ) *
          ((system χ u hc Λ s).linkEmb e (shift u false) *
            (system χ u hc Λ s).matterEmb (Λ.src e) (∑ σ, destroy σ)))) := by
  rw [higgsHamiltonian, quarticHamiltonian_eq_add, hermitianHamiltonian_eq_sum]
  simp only [smul_momentumDensity_add_smul_density, map_add _ _ (_ • density ^ 2),
    Finset.sum_add_distrib, map_smul _ _ (density ^ 2)]
  abel

variable {f κ M t lam}

omit [DecidableEq E] [Fintype V] [AddCommGroup F] in
/-- The conditions for a bound from below: electric energies that are bounded from below,
`κ_v ≥ 0`, `λ_v ≥ 0`, and a mass term of at least the hopping rate where `λ_v = 0`. -/
theorem isSemibounded_higgs (hf : ∀ e, BddBelow (Set.range (f e))) (hκ : ∀ v, 0 ≤ κ v)
    (hlam : ∀ v, 0 ≤ lam v) (hM : ∀ v, lam v = 0 → hopRate Λ t v ≤ M v) :
    IsSemibounded Λ f (fun v m n ↦ (κ v + M v) * (m + n + 1)) (fun v ↦ M v - κ v) t lam where
  electric := hf
  quartic_nonneg := hlam
  onsite v := ⟨κ v + M v, 0, fun m n ↦ (sub_zero _).le, by linarith [hκ v],
    fun h0 ↦ by linarith [hM v h0]⟩

omit [DecidableEq E] [Fintype V] [AddCommGroup F] in
/-- The conditions for a compact resolvent. -/
theorem isConfining_higgs (hf : ∀ e a, {l | f e l ≤ a}.Finite) (hκ : ∀ v, 0 < κ v)
    (hlam : ∀ v, 0 ≤ lam v) (hM : ∀ v, lam v = 0 → hopRate Λ t v < M v) :
    IsConfining Λ f (fun v m n ↦ (κ v + M v) * (m + n + 1)) (fun v ↦ M v - κ v) t lam where
  electric := hf
  quartic_nonneg := hlam
  onsite v := ⟨κ v + M v, 0, fun m n ↦ (sub_zero _).le, by linarith [hκ v],
    fun h0 ↦ by linarith [hM v h0]⟩

/-- **The Hamiltonian of a charged scalar field with a Higgs potential is essentially
self-adjoint.** For `λ_v > 0` the mass terms may have either sign and the hopping amplitudes are
arbitrary. -/
theorem isSelfAdjoint_closure_higgsHamiltonian (hf : ∀ e, BddBelow (Set.range (f e)))
    (hκ : ∀ v, 0 ≤ κ v) (hlam : ∀ v, 0 ≤ lam v) (hM : ∀ v, lam v = 0 → hopRate Λ t v ≤ M v)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    IsSelfAdjoint (operatorOn (toL2 (configBasis Bool F V E))
      (higgsHamiltonian χ u hc Λ s plaq β f κ M t lam)).closure :=
  isSelfAdjoint_closure_quarticHamiltonian χ u hc Λ s plaq β
    (isSemibounded_higgs Λ hf hκ hlam hM) hloop

/-- **The ground state of a charged scalar field with a Higgs potential** in the physical Hilbert
space. -/
theorem exists_groundState_higgsHamiltonian (hf : ∀ e a, {l | f e l ≤ a}.Finite)
    (hκ : ∀ v, 0 < κ v) (hlam : ∀ v, 0 ≤ lam v) (hM : ∀ v, lam v = 0 → hopRate Λ t v < M v)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    ∃ (E₀ : ℝ) (Ω : ℓ²(Config Bool F V E, ℂ)),
      Ω ∈ (system χ u hc Λ s).physicalL2 (configBasis Bool F V E) ∧ ‖Ω‖ = 1 ∧
      (Ω, (E₀ : ℂ) • Ω) ∈ (operatorOn (toL2 (configBasis Bool F V E))
        (higgsHamiltonian χ u hc Λ s plaq β f κ M t lam)).closure.graph ∧
      ∀ x y, (x, y) ∈ (operatorOn (toL2 (configBasis Bool F V E))
          (higgsHamiltonian χ u hc Λ s plaq β f κ M t lam)).closure.graph →
        x ∈ (system χ u hc Λ s).physicalL2 (configBasis Bool F V E) →
          E₀ * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re :=
  exists_groundState_physicalL2 χ u hc Λ s plaq β (isConfining_higgs Λ hf hκ hlam hM) hloop

end General

/-! ### The gauge group `U(1)` -/

section U1

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)

/-- **The `U(1)` gauge theory with a charged scalar field and the potential
`μ φ†φ + λ (φ†φ)²`**, for the couplings `x`, `μ` and `λ`; see the module docstring for the source of
the case `λ = 0` and `μ = (m/q)²`. -/
abbrev higgsHamiltonianU1 (x μ lam : ℝ) : Module.End ℂ (StateSpace Bool ℤ V E) :=
  higgsHamiltonian (integerPairing Circle.toUnits) 1 (integerPairing_one Circle.toUnits) Λ s plaq β
    (fun _ l ↦ (l : ℝ) ^ 2) (fun _ ↦ x) (fun _ ↦ μ + 2 * x) (fun _ ↦ -(x : ℂ)) fun _ ↦ lam

/-- **Without the quartic term the Hamiltonian is that of `eq:Hamil3`** of arXiv:1909.12657v3
(`supple_bsm_jz.tex`, lines 69–74) with `μ = (m/q)²`, on an arbitrary lattice and with magnetic
terms. -/
theorem higgsHamiltonianU1_zero (x μ : ℝ) :
    higgsHamiltonianU1 Λ s plaq β x μ 0 =
      hermitianHamiltonian (integerPairing Circle.toUnits) 1 (integerPairing_one Circle.toUnits) Λ s
        plaq β (fun _ l ↦ (l : ℝ) ^ 2) (fun _ m n ↦ (μ + 3 * x) * (m + n + 1)) (fun _ ↦ μ + x)
        fun _ ↦ -(x : ℂ) := by
  rw [higgsHamiltonianU1, higgsHamiltonian, show (fun _ : V ↦ (0 : ℝ)) = 0 from rfl,
    quarticHamiltonian_zero]
  congr 1
  · funext v m n
    ring
  · funext v
    ring

omit [DecidableEq E] [Fintype V] in
theorem isSemibounded_higgsU1 {x lam : ℝ} (μ : ℝ) (hx : 0 ≤ x) (hlam : 0 < lam) :
    IsSemibounded Λ (fun (_ : E) (l : ℤ) ↦ (l : ℝ) ^ 2)
      (fun _ m n ↦ (x + (μ + 2 * x)) * (m + n + 1)) (fun _ ↦ μ + 2 * x - x) (fun _ ↦ -(x : ℂ))
      fun _ ↦ lam :=
  isSemibounded_higgs Λ (κ := fun _ ↦ x) (M := fun _ ↦ μ + 2 * x)
    (fun _ ↦ ⟨0, Set.forall_mem_range.mpr fun _ ↦ sq_nonneg _⟩) (fun _ ↦ hx) (fun _ ↦ hlam.le)
    fun _ h ↦ (hlam.ne' h).elim

/-- **Essential self-adjointness for the potential `μ |φ|² + λ |φ|⁴`**: for `λ > 0`, `x ≥ 0`, every
real `μ` of either sign, all magnetic couplings and every background charge. -/
theorem isSelfAdjoint_closure_higgsHamiltonianU1 {x lam : ℝ} (μ : ℝ) (hx : 0 ≤ x) (hlam : 0 < lam)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    IsSelfAdjoint (operatorOn (toL2 (configBasis Bool ℤ V E))
      (higgsHamiltonianU1 Λ s plaq β x μ lam)).closure :=
  isSelfAdjoint_closure_quarticHamiltonian _ _ _ Λ s plaq β (isSemibounded_higgsU1 Λ μ hx hlam)
    hloop

/-- **The ground state for the potential `μ |φ|² + λ |φ|⁴`** in the physical Hilbert space: for
`λ > 0`, `x > 0`, every real `μ` of either sign, all magnetic couplings and every background
charge. -/
theorem exists_groundState_higgsHamiltonianU1 {x lam : ℝ} (μ : ℝ) (hx : 0 < x) (hlam : 0 < lam)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    ∃ (E₀ : ℝ) (Ω : ℓ²(Config Bool ℤ V E, ℂ)),
      Ω ∈ (system (integerPairing Circle.toUnits) 1 (integerPairing_one Circle.toUnits)
        Λ s).physicalL2 (configBasis Bool ℤ V E) ∧ ‖Ω‖ = 1 ∧
      (Ω, (E₀ : ℂ) • Ω) ∈ (operatorOn (toL2 (configBasis Bool ℤ V E))
        (higgsHamiltonianU1 Λ s plaq β x μ lam)).closure.graph ∧
      ∀ y z, (y, z) ∈ (operatorOn (toL2 (configBasis Bool ℤ V E))
          (higgsHamiltonianU1 Λ s plaq β x μ lam)).closure.graph →
        y ∈ (system (integerPairing Circle.toUnits) 1 (integerPairing_one Circle.toUnits)
          Λ s).physicalL2 (configBasis Bool ℤ V E) → E₀ * ‖y‖ ^ 2 ≤ (⟪y, z⟫_ℂ).re := by
  refine exists_groundState_higgsHamiltonian _ _ _ Λ s plaq β (fun _ a ↦ ?_) (fun _ ↦ hx)
    (fun _ ↦ hlam.le) (fun _ h ↦ (hlam.ne' h).elim) hloop
  refine (Set.finite_Icc (-⌈a⌉) ⌈a⌉).subset fun l (hl : (l : ℝ) ^ 2 ≤ a) ↦ abs_le.mp ?_
  have h1 : (|l| : ℤ) ≤ l ^ 2 := by
    rw [← sq_abs]
    rcases (abs_nonneg l).eq_or_lt with h0 | h0
    · simp [← h0]
    · nlinarith
  have h2 : ((l ^ 2 : ℤ) : ℝ) ≤ (⌈a⌉ : ℝ) := by
    push_cast
    exact hl.trans (Int.le_ceil a)
  exact h1.trans (by exact_mod_cast h2)

end U1

end ChargedScalar

end LGT

end
