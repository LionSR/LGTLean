/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless
import LGTLean.Models.SU2Lattice.ChargeSupport
import LGTLean.Models.SU2Lattice.VacuumDressing

/-!
# The mass gap of `SU(2)` lattice gauge theory at strong coupling, with the magnetic term

The Kogut–Susskind Hamiltonian of `SU(2)` without dynamical matter, with the spins of the links cut
off at `j ≤ N/2`, is

  `H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)`.

On a finite lattice whose plaquettes have between one and `k` links, with every link in at most `d`
plaquettes, and for `4 e |β| (5/2)^k d (k + 1) ≤ (3/8) g²`, this file proves, with
`δ = (3/8) g² - 4 e |β| (5/2)^k d > 0`:

* the Hamiltonian has a unique ground state among the states with `j_e ≤ N/2`; it is gauge
  invariant, and every other energy is at least `δ` higher;
* every other energy with a gauge-invariant eigenstate is at least `δ` times the length of a
  shortest cycle of the lattice higher.

All energies are real. The constants depend neither on the size of the lattice nor on the spin
cutoff `N`. The lattice spacing is fixed and the coupling is strong: this is not the mass gap of the
continuum theory, which is approached at weak coupling. Static charges are treated in
`LGTLean/Models/SU2Lattice/Confinement.lean`.

**Scope restriction (finite lattice, spin cutoff):** the source works on the infinite lattice with
all spins and at order zero in the magnetic term. See
`docs/paper-gaps/zcr16_su2_mass_gap_confinement.tex`. The cutoff is removed, for the min–max values,
in `LGTLean/Models/SU2Lattice/UntruncatedGap.lean`.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham`, with `β = -1/(2g²)`; of the
strong-coupling picture: lines 1075–1157. The bounds with the magnetic term are ours, by the
expansion of `LGTLean/Reduction/ProductVacuum/Gap.lean`.

## Main definitions

* `LGT.SU2Lattice.Untruncated.gaugeCouplings`, `LGT.SU2Lattice.Untruncated.gaugeHamiltonian` — the
  Hamiltonian `H`, on the states of any system of static or absent matter.
* `LGT.SU2Lattice.Untruncated.IsGappedVacuum` — a gauge-invariant unique ground state with a gap.

## Main results

* `LGT.SU2Lattice.Untruncated.exists_isGappedVacuum` — the mass gap on a finite lattice.
-/

open ManyBody
open scoped TensorProduct Matrix ComplexOrder

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]

/-! ### The Hamiltonian -/

section Hamiltonian

variable (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D) (Λ : Lattice V E)
  (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

/-- **The couplings of the Kogut–Susskind Hamiltonian of `SU(2)`** without mass and hopping terms:
the electric energy `(g²/2) j(j+1)` on every link and `β` for both orientations of every plaquette.
The coupling `C` of the links is that of all spins (`LGT.SU2Irreps.normCoupling`) or the one cut off
at `j ≤ N/2` (`LGT.SU2Lattice.Untruncated.truncatedCoupling`). Source: arXiv:1503.02312v2,
`eq:KS_Ham`, with `β = -1/(2g²)`. -/
def gaugeCouplings :
    (GaugeSystem.tensor Λ (fun _ : E ↦ C.gaugeLink) matter).KogutSusskind (P ⊕ P) Empty where
  electric _ := RepBasis.electric (casimir (g2 : ℂ))
  electric_mem _ := RepBasis.electric_mem_invariants _ _
  mass _ := 0
  mass_mem _ := zero_mem _
  plaquette := Sum.elim plaq fun p ↦ ⟨(plaq p).1, (plaq p).2.reverse⟩
  plaquetteCoupling _ := (β : ℂ)
  hop := Empty.elim
  hopCoupling := Empty.elim

/-- **The Kogut–Susskind Hamiltonian of `SU(2)`**,
`H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)`, for a coupling `C` of the links, with all
spins or with the spins cut off, on the states of the links and of matter that does not enter `H`:
no matter (`LGT.RepBasis.pureSystem`) or static charges
(`LGT.SU2Lattice.Untruncated.staticSystem`). Source: arXiv:1503.02312v2, `eq:KS_Ham`. -/
def gaugeHamiltonian : Module.End ℂ
    ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :=
  (gaugeCouplings C Λ plaq g2 β matter).interaction.hamiltonian

theorem gaugeHamiltonian_eq :
    gaugeHamiltonian C Λ plaq g2 β matter =
      (GaugeSystem.tensor Λ (fun _ : E ↦ C.gaugeLink) matter).electric
          (fun _ ↦ RepBasis.electric (casimir (g2 : ℂ))) +
        ∑ p, (β : ℂ) •
          ((GaugeSystem.tensor Λ (fun _ : E ↦ C.gaugeLink) matter).wilsonLoop (plaq p).2 +
            (GaugeSystem.tensor Λ (fun _ : E ↦ C.gaugeLink) matter).wilsonLoop
              (plaq p).2.reverse) := by
  have h : gaugeHamiltonian C Λ plaq g2 β matter =
      ∑ i, (gaugeCouplings C Λ plaq g2 β matter).term i := rfl
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [GaugeSystem.KogutSusskind.term, gaugeCouplings, map_zero, Finset.sum_const_zero,
    zero_add, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Sum.elim_inl, Sum.elim_inr,
    smul_add, Finset.sum_add_distrib]
  rfl

/-- The Hamiltonian of the pure theory, for a coupling of the links. -/
abbrev pureHamiltonian :
    Module.End ℂ (RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  gaugeHamiltonian C Λ plaq g2 β fun _ ↦ Matter.trivial D (Module.End ℂ (Unit →₀ ℂ))

end Hamiltonian

omit [DecidableEq V] [Fintype V] in
/-- The operator `1 ⊗ A` on `M ⊗ ℂ^Ω` for the matrix `A` of the Hamiltonian. -/
theorem lTensor_loopHamiltonian {Λ : Lattice V E} {N : ℕ}
    (A : ∀ x, Λ.Path x x → ConfigMatrix E N) (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)
    (M : Type*) [AddCommGroup M] [Module ℂ M] :
    (loopHamiltonian A plaq g2 β).mulVecLin.lTensor M =
      (Matrix.diagonal fun y : Config (fun _ : E ↦ TruncatedLabel N) ↦
        ∑ e, casimir (g2 : ℂ) (y e).1).mulVecLin.lTensor M +
      ∑ p, (β : ℂ) • ((A _ (plaq p).2).mulVecLin.lTensor M +
        (A _ (plaq p).2.reverse).mulVecLin.lTensor M) := by
  have hdiag : (Matrix.diagonal fun x : Config (fun _ : E ↦ TruncatedLabel N) ↦
      (ProductVacuum.energy (linkEnergy (E := E) N g2) x : ℂ)) =
      Matrix.diagonal fun y ↦ ∑ e, casimir (g2 : ℂ) (y e).1 := by
    congr 1
    funext y
    rw [ProductVacuum.energy, casimir_eq_realCasimir, Complex.ofReal_sum]
  let F : ConfigMatrix E N →ₗ[ℂ]
      Module.End ℂ (M ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) :=
    LinearMap.lTensorHom M ∘ₗ Matrix.mulVecBilin ℂ ℂ
  have hF : ∀ A, F A = A.mulVecLin.lTensor M := fun _ ↦ rfl
  simp only [← hF]
  rw [loopHamiltonian, hdiag, map_add, map_sum]
  simp only [map_smul, map_add]

variable (D) (hD : ∀ g, (D g).det = 1) (Λ : Lattice V E) (N : ℕ)
  (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)

/-- The matrix of the Hamiltonian with the spins cut off at `j ≤ N/2`, on the truncated
configurations. -/
abbrev hamiltonianMatrix : ConfigMatrix E N :=
  loopHamiltonian (fun _ p ↦ truncatedLoop D hD Λ N p) plaq g2 β

/-- The matrices of the truncated Wilson loops form a loop family. -/
theorem isLoopFamily_truncatedLoop : IsLoopFamily D hD Λ N fun _ p ↦ truncatedLoop D hD Λ N p :=
  isLoopFamily_loopMatrix D hD Λ N (isColumnBounded_truncatedCoupling_U D hD N)
    (isColumnBounded_truncatedCoupling_Urev D hD N) (isAdjoint_truncatedCoupling_U D hD N)

/-- **The Hamiltonian acts on the truncated states by its matrix.** -/
theorem gaugeHamiltonian_lTensor_configState {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) :
    gaugeHamiltonian (truncatedCoupling D hD N) Λ plaq g2 β matter
        ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ) =
      (configState E N).lTensor (⨂[ℂ] v, MM v)
        ((hamiltonianMatrix D hD Λ N plaq g2 β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ) := by
  rw [gaugeHamiltonian_eq, lTensor_loopHamiltonian, LinearMap.add_apply, LinearMap.add_apply,
    electric_lTensor_configState, LinearMap.sum_apply, LinearMap.sum_apply, map_add, map_sum]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
    wilsonLoop_lTensor_configState]

variable {g2 β} {k d : ℕ}

/-! ### Eigenstates -/

section Eigenstates

variable {D hD Λ N plaq} {δ E₀ : ℝ} {S : (ConfigMatrix E N)ˣ}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}

/-- The eigenstates among the truncated states are the eigenvectors of the matrix. -/
theorem mulVecLin_lTensor_eq {lam : ℂ}
    {Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)}
    (h : gaugeHamiltonian (truncatedCoupling D hD N) Λ plaq g2 β matter
      ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ) =
        lam • (configState E N).lTensor (⨂[ℂ] v, MM v) Φ) :
    (hamiltonianMatrix D hD Λ N plaq g2 β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ = lam • Φ := by
  rw [gaugeHamiltonian_lTensor_configState, ← map_smul] at h
  exact lTensor_injective_of_injective (configState_injective N) h

/-- **The energies on the truncated states are real and at least `E₀`**, for any matter, and every
energy other than `E₀` is at least `E₀ + δ`. -/
theorem exists_eq_ofReal_of_mem_truncatedStates
    (hS : IsGaugeDressing D hD Λ N (hamiltonianMatrix D hD Λ N plaq g2 β) δ S E₀)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))}
    (hΨ : Ψ ∈ truncatedStates E MM N) (hne : Ψ ≠ 0) {lam : ℂ}
    (h : gaugeHamiltonian (truncatedCoupling D hD N) Λ plaq g2 β matter Ψ = lam • Ψ) :
    ∃ t : ℝ, lam = t ∧ (t = E₀ ∨ E₀ + δ ≤ t) := by
  obtain ⟨Φ, rfl⟩ := hΨ
  have hΦ : Φ ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
  have h1 := mulVecLin_lTensor_eq h
  obtain ⟨m, hm⟩ := exists_matterComponent_ne_zero (Module.Free.chooseBasis ℂ _) hΦ
  have hreal := ofReal_re_of_mulVec_eq
    ((isLoopFamily_truncatedLoop D hD Λ N).isHermitian plaq g2 β) hm (mulVec_matterComponent h1 _)
  rw [← hreal] at h1
  exact ⟨lam.re, hreal.symm, hS.eq_or_add_le hΦ h1⟩

end Eigenstates

/-! ### The mass gap -/

/-- The states of the pure theory with `j_e ≤ N/2` on every link. -/
abbrev pureTruncatedStates (V E : Type*) [Finite V] [Fintype E] [DecidableEq E] (N : ℕ) :
    Submodule ℂ (RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  truncatedStates E (fun _ : V ↦ Unit →₀ ℂ) N

variable (g2 β) in
/-- **A gapped vacuum** `Ω` of the pure `SU(2)` theory with the spins cut off at `j ≤ N/2`: a
gauge-invariant ground state of energy `E₀`, unique up to a scalar among the truncated states, such
that every other energy is at least `E₀ + δ`, and at least `E₀ + δ·girth(Λ)` if it has a
gauge-invariant eigenstate. -/
structure IsGappedVacuum (δ E₀ : ℝ) (Ω : RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :
    Prop where
  ne_zero : Ω ≠ 0
  /-- The spins of `Ω` are at most `N/2`. -/
  mem_truncatedStates : Ω ∈ pureTruncatedStates V E N
  /-- `Ω` is gauge invariant. -/
  mem_physical : Ω ∈ (RepBasis.pureSystem (truncatedCoupling D hD N) Λ).physical
  /-- `Ω` has energy `E₀`. -/
  apply_eq : pureHamiltonian (truncatedCoupling D hD N) Λ plaq g2 β Ω = (E₀ : ℂ) • Ω
  /-- The ground state is unique. -/
  exists_eq_smul : ∀ Ψ ∈ pureTruncatedStates V E N,
    pureHamiltonian (truncatedCoupling D hD N) Λ plaq g2 β Ψ = (E₀ : ℂ) • Ψ → ∃ c : ℂ, Ψ = c • Ω
  /-- All energies are real, and those other than `E₀` are at least `E₀ + δ`. -/
  gap : ∀ Ψ ∈ pureTruncatedStates V E N, Ψ ≠ 0 → ∀ lam : ℂ,
    pureHamiltonian (truncatedCoupling D hD N) Λ plaq g2 β Ψ = lam • Ψ →
      ∃ t : ℝ, lam = t ∧ (t = E₀ ∨ E₀ + δ ≤ t)
  /-- **The mass gap**: the energies other than `E₀` with a gauge-invariant eigenstate are at least
  `E₀ + δ·girth(Λ)`. -/
  mass_gap : ∀ Ψ ∈ pureTruncatedStates V E N,
    Ψ ∈ (RepBasis.pureSystem (truncatedCoupling D hD N) Λ).physical → Ψ ≠ 0 → ∀ lam : ℂ,
      pureHamiltonian (truncatedCoupling D hD N) Λ plaq g2 β Ψ = lam • Ψ →
        ∃ t : ℝ, lam = t ∧ (t = E₀ ∨ E₀ + δ * Λ.girth ≤ t)

variable {D hD Λ N plaq} {δ E₀ : ℝ} {S : (ConfigMatrix E N)ˣ}

/-- **The dressed vacuum is a gapped vacuum of the pure theory.** -/
theorem isGappedVacuum_of_isGaugeDressing
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M)
    (hS : IsGaugeDressing D hD Λ N (hamiltonianMatrix D hD Λ N plaq g2 β) δ S E₀) :
    IsGappedVacuum D hD Λ N plaq g2 β δ E₀
      ((configState E N).lTensor _ (noMatter V ⊗ₜ[ℂ] (S.val *ᵥ Pi.single (zeroFlux E N) 1))) := by
  refine ⟨?_, ⟨_, rfl⟩, hS.dressed_mem_physical _, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [LinearMap.lTensor_tmul, ← TensorProduct.tmul_zero (⨂[ℂ] _ : E, _) (noMatter V)] at h
    exact hS.dressed_ne_zero (configState_injective N
      ((tmul_right_injective_of_ne_zero noMatter_ne_zero h).trans (map_zero _).symm))
  · rw [pureHamiltonian, gaugeHamiltonian_lTensor_configState, LinearMap.lTensor_tmul,
      Matrix.mulVecLin_apply, hS.mulVec_eq, TensorProduct.tmul_smul, map_smul]
  · rintro _ ⟨Φ, rfl⟩ h
    obtain ⟨c, hc⟩ := hS.exists_eq_smul (mulVecLin_lTensor_eq h)
    exact ⟨c, by rw [← map_smul, ← hc]⟩
  · exact fun Ψ hΨ hne lam h ↦ exists_eq_ofReal_of_mem_truncatedStates hS hΨ hne h
  · intro Ψ hΨ hphys hne lam h
    obtain ⟨t, rfl, -⟩ := exists_eq_ofReal_of_mem_truncatedStates hS hΨ hne h
    obtain ⟨Φ, rfl⟩ := hΨ
    exact ⟨t, rfl, hS.eq_or_girth_le _ hSU hphys (fun h0 ↦ hne (by rw [h0, map_zero]))
      (mulVecLin_lTensor_eq h)⟩

variable (D hD Λ N plaq)

/-- **The mass gap of `SU(2)` lattice gauge theory at strong coupling**, with the magnetic term and
with the spins cut off at `j ≤ N/2`, on any finite lattice. If the plaquettes have at least one and
at most `k` links, every link lies in at most `d` plaquettes, and
`4 e |β| (5/2)^k d (k + 1) ≤ (3/8) g²`, the Hamiltonian
`H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)` has a unique ground state, which is gauge
invariant, and every other energy with a gauge-invariant eigenstate is higher by at least
`δ·girth(Λ)`, `δ = (3/8) g² - 4 e |β| (5/2)^k d ≥ (3/8) g² k/(k + 1)`. The bounds do not depend on
the size of the lattice or on `N`. -/
theorem exists_isGappedVacuum (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M)
    (hg : 0 < g2) (h0 : ∀ p, (plaq p).2.length ≠ 0) (hk : ∀ p, (plaq p).2.length ≤ k)
    (hk1 : 1 ≤ k) (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d * (k + 1) ≤ g2 / 2 * (3 / 4)) :
    ∃ E₀ Ω, IsGappedVacuum D hD Λ N plaq g2 β (linkGap g2 β k d) E₀ Ω := by
  obtain ⟨S, E₀, hS⟩ := (isLoopFamily_truncatedLoop D hD Λ N).exists_isGaugeDressing hg h0 hk hk1 hd
    hstrong
  exact ⟨E₀, _, isGappedVacuum_of_isGaugeDressing hSU hS⟩

end Untruncated

end SU2Lattice

end LGT

end
