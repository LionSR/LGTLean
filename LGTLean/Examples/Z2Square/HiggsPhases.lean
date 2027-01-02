/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.HiggsModel
import LGTLean.Examples.Z2Square.TwoFieldPhases

/-!
# The phases of the `ℤ₂` gauge theory with dynamical charges in two dimensions

The `ℤ₂` gauge theory with Higgs matter on the `L × L` torus (`LGT.Z2.higgsHamiltonian`),

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v σ^x_v - h Σ_e σ^z_{src e} Z_e σ^z_{dst e}`, `b, J > 0`,

on its gauge-invariant states, `σ^x_v A_v Ψ = Ψ` for every vertex. A charge costs the energy `2 J`,
and `h` is the coupling of the hopping of the charges and of their creation in pairs. For `h = 0`
the charges do not move, and the states without charges are those of the pure gauge theory.

* `LGT.Z2.HasHiggsOrder` — the deconfined phase: on the gauge-invariant states four levels with
  energies within `C e^{-cL}` of each other, and a gap above them that is uniform in `L`.
* `LGT.Z2.HasHiggsUniqueGap` — one gauge-invariant ground state and a gap on every torus.
* `LGT.Z2.exists_higgsPhases` — with the critical value `l` of the pure gauge theory
  - **the deconfined phase survives dynamical charges**: for every `κ₀ < l b / 2` there is `h₀ > 0`
    such that it holds for all `|κ| ≤ κ₀`, `|h| ≤ h₀`;
  - the same for `|h| ≤ h₁ < l J / 2` and small `|κ|`;
  - **the confinement region and the Higgs region are one phase**: for `√(κ² + h²) > 96 e (b + J)`
    there is one ground state with a gap of at least `√(κ² + h²)`, so along the arc from large `κ`
    to large `h` the gap does not close, and there is no deconfined phase;
  - every connected set of parameters from the deconfined phase to the strong couplings contains a
    point of the boundary of the deconfined phase.

*Proof.* In the unitary gauge (`LGT.Z2.hamiltonian_unitaryGauge`) the theory is the toric code in
two fields on all states of the links, and the statements are those of
`LGTLean/Examples/Z2Square/TwoFieldPhases.lean`.

That there is no phase boundary between the confinement and the Higgs regions for a Higgs field in
the fundamental representation is due to E. Fradkin and S. H. Shenker, Phys. Rev. D 19, 3682 (1979)
(abstract), in the Euclidean formulation. **What is not proved here**: that the gap closes at the
boundary of the deconfined phase; anything between the neighbourhood of the axes and the strong
couplings; and the values of `l` and `h₀`. The group is `ℤ₂` and the lattice has two dimensions.
-/

open Set

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement

/-! ### Levels under an isometry onto a subspace -/

section Transfer

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {U : A →ₗ[ℂ] B} {W : Submodule ℂ B} {T : Module.End ℂ A} {T' : Module.End ℂ B}

/-- The eigenvectors in the image of an injective map that intertwines two operators. -/
theorem eigen_iff_of_intertwine (hU : Function.Injective U) (hT : ∀ φ, T' (U φ) = U (T φ)) (φ : A)
    (μ : ℂ) : T' (U φ) = μ • U φ ↔ T φ = μ • φ := by
  rw [hT, ← map_smul, hU.eq_iff]

/-- **The low levels in the subspace `W = U A` are those in `A`.** -/
theorem levels_iff_of_intertwine {ι : Type*} (hU : Function.Injective U)
    (hW : LinearMap.range U = W) (hT : ∀ φ, T' (U φ) = U (T φ)) (E : ι → ℝ) (x₀ : ℝ) :
    (∃ ψ : ι → B, LinearIndependent ℂ ψ ∧ (∀ i, ψ i ∈ W ∧ T' (ψ i) = (E i : ℂ) • ψ i) ∧
      ∀ φ ∈ W, φ ≠ 0 → ∀ μ : ℂ, T' φ = μ • φ →
        ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ (range ψ) ∨ x₀ ≤ x)) ↔
    ∃ ψ : ι → A, LinearIndependent ℂ ψ ∧ (∀ i, T (ψ i) = (E i : ℂ) • ψ i) ∧
      ∀ φ, φ ≠ 0 → ∀ μ : ℂ, T φ = μ • φ →
        ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ (range ψ) ∨ x₀ ≤ x) := by
  have hspan : ∀ (ψ : ι → A) (φ : A), U φ ∈ Submodule.span ℂ (range fun i ↦ U (ψ i)) ↔
      φ ∈ Submodule.span ℂ (range ψ) := fun ψ φ ↦ by
    have h1 : (range fun i ↦ U (ψ i)) = U '' range ψ := range_comp U ψ
    rw [h1, ← Submodule.map_span, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, h2⟩ ↦ hU h2 ▸ hy, fun h ↦ ⟨φ, h, rfl⟩⟩
  constructor
  · rintro ⟨ψ, hli, hψ, hgap⟩
    have h1 : ∀ i, ∃ y, U y = ψ i := fun i ↦ by
      have := (hψ i).1
      rwa [← hW] at this
    choose y hy using h1
    obtain rfl : (fun i ↦ U (y i)) = ψ := funext hy
    refine ⟨y, LinearIndependent.of_comp U hli, fun i ↦
      (eigen_iff_of_intertwine hU hT _ _).1 (hψ i).2, fun φ hφ μ hμ ↦ ?_⟩
    obtain ⟨x, hx, h2⟩ := hgap (U φ) (hW ▸ LinearMap.mem_range_self U φ)
      (fun h ↦ hφ (hU (by rw [h, map_zero]))) μ ((eigen_iff_of_intertwine hU hT _ _).2 hμ)
    exact ⟨x, hx, h2.imp_left (hspan y φ).1⟩
  · rintro ⟨ψ, hli, hψ, hgap⟩
    refine ⟨fun i ↦ U (ψ i), hli.map_injOn U hU.injOn, fun i ↦
      ⟨hW ▸ LinearMap.mem_range_self U _, (eigen_iff_of_intertwine hU hT _ _).2 (hψ i)⟩,
      fun φ' hφ' hφ0 μ hμ ↦ ?_⟩
    rw [← hW] at hφ'
    obtain ⟨φ, rfl⟩ := hφ'
    obtain ⟨x, hx, h2⟩ := hgap φ (fun h ↦ hφ0 (by rw [h, map_zero])) μ
      ((eigen_iff_of_intertwine hU hT _ _).1 hμ)
    exact ⟨x, hx, h2.imp_left (hspan ψ φ).2⟩

end Transfer

/-! ### The theory on the torus -/

variable (L : ℕ) [NeZero L]

/-- **The `ℤ₂` gauge theory with Higgs matter on the `L × L` torus**,
`κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v σ^x_v - h Σ_e σ^z Z_e σ^z`, a Kogut–Susskind Hamiltonian with
matter. -/
def higgsHamiltonian (κ b J h : ℝ) :
    Module.End ℂ (HiggsSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :=
  (higgsCouplings (squareTorus L) (fun v ↦ ⟨v, squarePlaquette v⟩) κ b J h).interaction.hamiltonian

/-- The gauge-invariant states of the matter and the links. -/
def higgsPhysical : Submodule ℂ (HiggsSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :=
  (higgsSystem (squareTorus L)).physical

/-- On the torus the Hamiltonian on the links is that of the toric code in two fields. -/
theorem linkFieldHamiltonian_torus (κ b J h : ℝ) :
    linkFieldHamiltonian (squareTorus L) (fun v ↦ ⟨v, squarePlaquette v⟩) κ b J h =
      twoFieldHamiltonian L κ b J h := by
  have h1 : ∀ e, (latticeSystem (squareTorus L)).linkEmb e (diagEnd fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) =
      linkZ L e := fun e ↦ LinearMap.ext fun φ ↦ linkFun_injective (funext fun g ↦ by
    rw [linkFun_diag, linkFun_linkZ])
  rw [linkFieldHamiltonian, twoFieldHamiltonian, toricCodeFieldHamiltonian, hamiltonian_eq]
  simp only [h1]
  rfl

/-- **The gauge theory with matter in the unitary gauge is the toric code in two fields.** -/
theorem higgsHamiltonian_unitaryGauge (κ b J h : ℝ)
    (φ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :
    higgsHamiltonian L κ b J h (unitaryGauge (squareTorus L) φ) =
      unitaryGauge (squareTorus L) (twoFieldHamiltonian L κ b J h φ) := by
  rw [← linkFieldHamiltonian_torus]
  exact hamiltonian_unitaryGauge _ _ κ b J h φ

/-- **The deconfined phase** of the theory with dynamical charges: on the gauge-invariant states
four levels with exponentially close energies, and a gap above them that is uniform in `L`. -/
def HasHiggsOrder (κ b J h : ℝ) : Prop :=
  ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∃ (E₀ : ℝ) (E : Fin 4 → ℝ), (∀ i, |E i - E₀| ≤ C * Real.exp (-(c * L))) ∧
      ∃ ψ : Fin 4 → HiggsSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
        LinearIndependent ℂ ψ ∧
        (∀ i, ψ i ∈ higgsPhysical L ∧ higgsHamiltonian L κ b J h (ψ i) = (E i : ℂ) • ψ i) ∧
        ∀ φ ∈ higgsPhysical L, φ ≠ 0 → ∀ μ : ℂ, higgsHamiltonian L κ b J h φ = μ • φ →
          ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ (range ψ) ∨ E₀ + g ≤ x)

/-- **One gauge-invariant ground state and a gap `g`, on every torus.** -/
def HasHiggsUniqueGap (κ b J h g : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], ∃ (E₀ : ℝ)
    (Ω : HiggsSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
      Ω ∈ higgsPhysical L ∧ Ω ≠ 0 ∧ higgsHamiltonian L κ b J h Ω = (E₀ : ℂ) • Ω ∧
      ∀ φ ∈ higgsPhysical L, φ ≠ 0 → ∀ μ : ℂ, higgsHamiltonian L κ b J h φ = μ • φ →
        ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ {Ω} ∨ E₀ + g ≤ x)

/-- The theory with dynamical charges is in the deconfined phase if and only if the toric code in
two fields has topological order at the same parameters. -/
theorem hasHiggsOrder_iff {κ b J h : ℝ} : HasHiggsOrder κ b J h ↔ HasTwoFieldOrder κ b J h := by
  refine exists_congr fun C ↦ exists_congr fun c ↦ exists_congr fun g ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists_congr fun L₀ ↦ forall_congr' fun L ↦ forall_congr' fun _ ↦
      forall_congr' fun _ ↦ exists_congr fun E₀ ↦ exists_congr fun E ↦ ?_
  rw [levels_iff_of_intertwine (W := higgsPhysical L) (unitaryGauge_injective (squareTorus L))
    (range_unitaryGauge (squareTorus L)) (higgsHamiltonian_unitaryGauge L κ b J h) E (E₀ + g)]
  constructor
  · rintro ⟨hE, ψ, h1, h2, h3⟩
    exact ⟨ψ, h1, fun i ↦ ⟨h2 i, hE i⟩, h3⟩
  · rintro ⟨ψ, h1, h2, h3⟩
    exact ⟨fun i ↦ (h2 i).2, ψ, h1, fun i ↦ (h2 i).1, h3⟩

/-- One ground state with a gap for the toric code in two fields implies the same for the
gauge-invariant states of the theory with dynamical charges. -/
theorem HasUniqueGap.higgs {κ b J h g : ℝ} (H : HasUniqueGap κ b J h g) :
    HasHiggsUniqueGap κ b J h g := by
  intro L _
  obtain ⟨E₀, Ω, hΩ, hE, hgap⟩ := H L
  have h1 := (levels_iff_of_intertwine (ι := Unit) (W := higgsPhysical L)
    (unitaryGauge_injective (squareTorus L))
    (range_unitaryGauge (squareTorus L)) (higgsHamiltonian_unitaryGauge L κ b J h) (fun _ ↦ E₀)
      (E₀ + g)).2 ⟨fun _ ↦ Ω, linearIndependent_unique_iff.2 hΩ, fun _ ↦ hE, by
        rwa [range_const]⟩
  obtain ⟨ψ, hli, hψ, h2⟩ := h1
  refine ⟨E₀, ψ (), (hψ ()).1, hli.ne_zero (), (hψ ()).2, ?_⟩
  have h3 : range ψ = {ψ ()} := range_unique
  rwa [h3] at h2

/-- The points `(κ, h)` in the deconfined phase of the theory with dynamical charges. -/
def deconfinedRegion (b J : ℝ) : Set (ℝ × ℝ) := {p | HasHiggsOrder p.1 b J p.2}

theorem deconfinedRegion_eq (b J : ℝ) : deconfinedRegion b J = orderRegion b J :=
  Set.ext fun _ ↦ hasHiggsOrder_iff

/-- **The phases of the `ℤ₂` gauge theory with dynamical charges in two dimensions.** There is a
number `l > 0`, for which the pure gauge theory has topological order if and only if
`κ < l b / 2`, such that for all `b, J > 0`: for every `κ₀ < l b / 2` the deconfined phase
contains a rectangle `|κ| ≤ κ₀`, `|h| ≤ h₀` with `h₀ > 0`, and for every `h₁ < l J / 2` a
rectangle `|κ| ≤ κ₁`, `|h| ≤ h₁` with `κ₁ > 0`; for `√(κ² + h²) > 96 e (b + J)` there is on every
torus one gauge-invariant ground state with a gap at least `√(κ² + h²)`, and no deconfined phase;
and every connected set with points of both kinds meets the boundary of the deconfined phase. -/
theorem exists_higgsPhases : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J : ℝ}, 0 < b → 0 < J →
      (∀ κ₀ < l * b / 2, ∃ h₀ > 0, ∀ κ h : ℝ, |κ| ≤ κ₀ → |h| ≤ h₀ → HasHiggsOrder κ b J h) ∧
      (∀ h₁ < l * J / 2, ∃ κ₁ > 0, ∀ κ h : ℝ, |κ| ≤ κ₁ → |h| ≤ h₁ → HasHiggsOrder κ b J h) ∧
      (∀ κ h : ℝ, 96 * Real.exp 1 * (b + J) < √(κ ^ 2 + h ^ 2) →
        HasHiggsUniqueGap κ b J h (√(κ ^ 2 + h ^ 2)) ∧ ¬ HasHiggsOrder κ b J h) ∧
      ∀ S : Set (ℝ × ℝ), IsPreconnected S → (S ∩ deconfinedRegion b J).Nonempty →
        (∃ q ∈ S, 96 * Real.exp 1 * (b + J) < √(q.1 ^ 2 + q.2 ^ 2)) →
          (S ∩ frontier (deconfinedRegion b J)).Nonempty := by
  obtain ⟨l, hl, h1, h2⟩ := exists_twoFieldOrder_rectangle
  simp only [hasHiggsOrder_iff, deconfinedRegion_eq]
  refine ⟨l, hl, h1, fun {b J} hb hJ ↦ ⟨fun κ₀ hκ₀ ↦ h2 hb hJ hκ₀, fun h₁ hh₁ ↦ ?_, fun κ h hs ↦ ?_,
    fun S hS ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩ ↦
      inter_frontier_orderRegion_nonempty hb.le hJ.le hS hp hq hp' hq'⟩⟩
  · obtain ⟨κ₁, hκ₁, h3⟩ := h2 hJ hb hh₁
    exact ⟨κ₁, hκ₁, fun κ h hκ hh ↦ (h3 h κ hh hκ).dual⟩
  · have h4 : 96 * Real.exp 1 * (|b| + |J|) < √(κ ^ 2 + h ^ 2) := by
      rwa [abs_of_pos hb, abs_of_pos hJ]
    exact ⟨(hasUniqueGap_of_lt h4).higgs, not_hasTwoFieldOrder_of_lt h4⟩

end LGT.Z2

end
