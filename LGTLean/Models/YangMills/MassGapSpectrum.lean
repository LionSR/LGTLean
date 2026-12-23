/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.HilbertSpace

/-!
# The mass gap and confinement in the spectrum of the self-adjoint Hamiltonian

The bounds of `LGTLean/Models/YangMills/MassGap.lean` at strong coupling, stated there for the
min–max values on algebraic states, become statements about the spectrum of a self-adjoint
operator. Let `G` be compact with a gap of the electric energy `E²` of a link above the constant
functions, and let `E²` have finitely many eigenvalues below every level
(`LGT.RepFunctions.IsProperCasimir`). Let `H_phys` be the closure of the Hamiltonian in the Hilbert
space of the gauge-invariant states. On a finite lattice with a cycle, at strong coupling
(`LGT.YangMills.massGap_spectrum`):

* `H_phys` is self-adjoint;
* its lowest spectral value is the vacuum energy `E₀`, an eigenvalue with one eigenvector up to a
  factor;
* the rest of its spectrum lies in `[E₀ + δ·girth(Λ), ∞)`.

With static charges for which every gauge-invariant state has at least `R` links carrying flux, the
spectrum lies in `[E₀ + δ R, ∞)` (`LGT.YangMills.static_spectrum`).

**Scope restriction (finite lattice):** the source works on the infinite lattice, at order zero in
the magnetic term. See `docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`.

Source of the strong-coupling picture: arXiv:1503.02312v2, lines 1095–1157. The bounds with the
magnetic term are ours.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {P : Type*} [Fintype P] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {c Δ v : ℝ}
  {k d : ℕ}

omit [DecidableEq V] [Fintype V] [Fintype E] in
/-- The energy of an excited link is positive at strong coupling. -/
theorem IsStrongCoupling.linkGap_pos {N : ℕ} (hs : IsStrongCoupling Λ N a plaq β c Δ v k d) :
    0 < linkGap Δ v k d := by
  refine lt_of_lt_of_le (mul_pos hs.pos (div_pos ?_ (by positivity))) hs.le_linkGap
  exact_mod_cast hs.one_le

omit [DecidableEq V] [Fintype V] [Fintype E] in
/-- The couplings of the links are positive at strong coupling. -/
theorem IsStrongCoupling.link_pos {N : ℕ} (hs : IsStrongCoupling Λ N a plaq β c Δ v k d)
    (hc : 0 < c) (e : E) : 0 < a e :=
  pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e)) hc.le

variable (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hT : IsColourBasis T)
  (hTh : ∀ i, (T i).1.IsHermitian) (hγ : ∀ i, ∃ γ, IsOneParameter D (T i).1 γ)

/-- **The physical Hamiltonian**: the closure of `H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + h.c.)` in the
Hilbert space of the gauge-invariant states. -/
abbrev physicalHamiltonian {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {κM : V → Type*} [∀ v, Fintype (κM v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (a : E → ℝ) (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) :=
  closedOperator bM μ hD (couplingHamiltonian Λ matter T a β plaq)
    (couplingHamiltonian_mem_physical matter hT a β plaq)

include hU hTh hγ

/-- **The mass gap in the spectrum of the self-adjoint Hamiltonian**, for a compact gauge group at
strong coupling, on a finite lattice with a cycle. On the Hilbert space of the gauge-invariant
states the Hamiltonian is self-adjoint; the vacuum energy `E₀` is in its spectrum; the eigenvectors
of `E₀` are the multiples of one unit vector; and every other point of the spectrum is a real number
at least `E₀ + δ·girth(Λ)`, where `δ·girth(Λ) > 0`. -/
theorem massGap_spectrum (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) (hTp : IsProperCasimir T)
    (hg : Λ.girth ≠ 0) :
    let H := physicalHamiltonian μ hD hT (noMatter V D) (noMatterBasis V) a β plaq
    let E₀ := vacuumEnergy Λ T μ a plaq β
    IsSelfAdjoint H ∧ (E₀ : ℂ) ∈ spectrumSet H ∧
      (∃ Ω, ‖Ω‖ = 1 ∧ ∀ x, (x, (E₀ : ℂ) • x) ∈ H.graph ↔ x ∈ Submodule.span ℂ {Ω}) ∧
      0 < linkGap Δ v k d * Λ.girth ∧
      ∀ z ∈ spectrumSet H, z ≠ E₀ → ∃ t : ℝ, z = t ∧ E₀ + linkGap Δ v k d * Λ.girth ≤ t := by
  intro H E₀
  have hEL := fun ψ hψ ↦ electric_mem_physical (Λ := Λ) (noMatter V D) hT a (ψ := ψ) hψ
  have hML := fun ψ hψ ↦ magnetic_mem_physical (Λ := Λ) (noMatter V D) β plaq (ψ := ψ) hψ
  have ha := hs.link_pos hc.pos
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_couplingHamiltonian (noMatterBasis V) μ (hD := hD)
    (noMatter V D) hU hTh hγ ha hTp β plaq hEL hML
  have hpos : 0 < linkGap Δ v k d * Λ.girth :=
    mul_pos hs.linkGap_pos (by exact_mod_cast Nat.pos_of_ne_zero hg)
  have hval : ritzValue (toStateSpace (noMatterBasis V) μ hD (system Λ (noMatter V D)).physical)
      ((couplingHamiltonian Λ (noMatter V D) T a β plaq).restrict
        (couplingHamiltonian_mem hEL hML)) 0 = E₀ := by
    rw [ritzValue_toStateSpace]
    exact minMaxValue_physical_zero_eq hD hU hT hTh hγ hc hs
  have key := h.hasSpectralGap (E₁ := E₀ + linkGap Δ v k d * Λ.girth)
    (injective_toStateSpace _ μ hU) (by
      rw [ritzBounds_toStateSpace]
      exact rayleighBounds_nonempty _ μ hD hU _
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (pureVacuum_mem_physical Λ))
        (finrank_span_singleton pureVacuum_ne_zero))
    (by rw [hval]; linarith) fun e he ↦ by
      rw [ritzBounds_toStateSpace] at he
      exact add_girth_le_of_mem_rayleighBounds hD hU hT hTh hγ hc hs he
  rw [hval] at key
  exact ⟨h.isSelfAdjoint_closure, key.1, key.2.1, hpos, key.2.2⟩

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κM : V → Type*} [∀ v, Fintype (κM v)]
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-- **Static charges in the spectrum of the self-adjoint Hamiltonian**, for a compact gauge group at
strong coupling and matter in arbitrary representations at the vertices. If at least `R` links carry
flux in every gauge-invariant state, the Hamiltonian on the Hilbert space of the gauge-invariant
states is self-adjoint and its spectrum consists of real numbers at least `E₀ + δ R`, with `E₀` the
vacuum energy of the pure theory. -/
theorem static_spectrum (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) (hTp : IsProperCasimir T) {R : ℕ}
    (hR : ∀ A : Finset E, IsFluxSupport Λ matter T A → R ≤ A.card) :
    let H := physicalHamiltonian μ hD hT matter bM a β plaq
    IsSelfAdjoint H ∧ ∀ z ∈ spectrumSet H, ∃ t : ℝ, z = t ∧
      vacuumEnergy Λ T μ a plaq β + linkGap Δ v k d * R ≤ t := by
  intro H
  obtain ⟨s, R', h⟩ := exists_isCompactResolvent_couplingHamiltonian bM μ (hD := hD) matter hU hTh
    hγ (hs.link_pos hc.pos) hTp β plaq
    (fun ψ hψ ↦ electric_mem_physical (Λ := Λ) matter hT a (ψ := ψ) hψ)
    (fun ψ hψ ↦ magnetic_mem_physical (Λ := Λ) matter β plaq (ψ := ψ) hψ)
  refine ⟨h.isSelfAdjoint_closure, fun z hz ↦ h.exists_le_of_mem_spectrumSet
    (injective_toStateSpace bM μ hU) (fun e he ↦ ?_) hz⟩
  rw [ritzBounds_toStateSpace] at he
  exact add_mul_le_of_mem_rayleighBounds_static hD hU hT hTh hγ bM hc hs hR he

end YangMills

end LGT

end
