/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ClassicalStrongCoupling
import LGTLean.Models.YangMills.ClassicalStrongCoupling
import LGTLean.Models.YangMills.LoopCharacters
import LGTLean.Models.YangMills.PhysicalHamiltonian
import LGTLean.Net.SchriefferWolff.SimpleLevels

/-!
# All energies of one `SU(2)` plaquette at strong coupling

Consider pure `SU(2)` gauge theory on a connected finite lattice with one independent closed path
`p`, such as one plaquette with `n` links: a spanning tree contains all links but one link `c` of
`p`. Every tree with one more link is of this form (`LGT.Lattice.SpanningTree.addLink`), so links
that hang on the plaquette are allowed. The Hamiltonian is

`H = Σ_e a_e E_e² + β Tr U_p + β̄ Tr U_p†`, `a_e > 0`,

without a truncation of the electric field. Let `A = Σ_{e ∈ p} a_e` and `b = 2 Re β`, so that
`H = Σ_e a_e E_e² + b Tr U_p`. The Hamiltonian of Kogut and Susskind has `a_e = g² / 2` and
`A = n g² / 2`.

* **The physical Hilbert space.** The characters `ψ_J(u) = χ_J(U_p)` of all spins `J / 2` form an
  orthonormal basis of the Hilbert space of all gauge-invariant vectors of `L²(SU(2)^E)`
  (`LGT.YangMills.loopHilbertBasis`). There `H` is the operator
  `(A / 4) J (J + 2) + b (S + S†)` on `ℓ²(ℕ)`, with the shift `S`
  (`LGT.YangMills.couplingHamiltonian_loopState_succ`).
* **The spectrum.** At strong coupling, `20 π |b| ≤ A`, the self-adjoint operator `H` has an
  orthonormal basis of eigenvectors `v_J`, `J = 0, 1, 2, …`, with simple eigenvalues
  `E_0 < E_1 < ⋯` and `|E_J - (A / 4) J (J + 2)| ≤ 80 π b² / A` for all `J`, and its spectrum is
  the set of the `E_J` (`LGT.YangMills.exists_hilbertBasis_onePlaquette`,
  `LGT.YangMills.spectrumSet_onePlaquette`). One unitary transformation diagonalizes `H` in the
  basis of the characters for all spins at the same time.

The condition `20 π |b| ≤ A` is a strong-coupling condition: for `a_e = g² / 2` and
`β = -1 / (2 g²)` it reads `g⁴ ≥ 40 π / n`. The theorem concerns one plaquette of a fixed lattice
and says nothing about the continuum limit.

The statements are not taken from a source.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct InnerProductSpace Real

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

/-- The defining representation of `SU(2)`. -/
local notation "D₂" => specialUnitaryHom (Fin 2)

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  (S : Λ.SpanningTree) {c : E} (hS : S.links = {c}ᶜ) {x : V} (p : Λ.Path x x)
  (hp : p.links.card = p.length) (hc : c ∈ p.links)

/-! ### Completeness -/

include hS hp hc in
/-- **Completeness**: on a lattice whose only closed path is `p`, every gauge-invariant algebraic
state is a finite combination of the states `ψ_J`. In the gauge that is trivial on the tree a
gauge-invariant state is a class function of the element of the remaining link. -/
theorem mem_span_loopState {ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D₂)}
    (hψ : ψ ∈ (system Λ (noMatter V D₂)).physical) :
    ψ ∈ Submodule.span ℂ (Set.range (loopState (noMatter V D₂) p fun _ ↦ 1)) := by
  have hinv : ∀ (h : V → specialUnitaryGroup (Fin 2) ℂ) u,
      value u ψ = value (fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e)) ψ := fun h u ↦ by
    have h1 := value_gauge (Λ := Λ) (noMatter V D₂) h u ψ
    rw [((system Λ (noMatter V D₂)).mem_physical_iff ψ).mp hψ h] at h1
    refine h1.trans ?_
    have h2 : ((matterSystem (noMatter V D₂)).gauge h : Module.End ℂ (⨂[ℂ] _ : V, ℂ)) = 1 := by
      rw [coe_gauge_matterSystem]
      exact PiTensorProduct.map_one
    rw [h2, one_apply_eq_self]
  -- the state as a function of the link outside the tree
  let o : E → specialUnitaryGroup (Fin 2) ℂ := 1
  let ℓ : (E → specialUnitaryGroup (Fin 2) ℂ) → specialUnitaryGroup (Fin 2) ℂ :=
    fun u ↦ S.loopHolonomy u c
  have hext : ∀ u, (fun e ↦ ((S.transport u)⁻¹ (Λ.src e))⁻¹ * u e * (S.transport u)⁻¹ (Λ.dst e)) =
      Function.update o c (ℓ u) := fun u ↦ by
    funext e
    rw [Pi.inv_apply, Pi.inv_apply, inv_inv]
    by_cases he : e = c
    · subst he
      rw [Function.update_self]
      rfl
    · rw [Function.update_of_ne he]
      exact S.loopHolonomy_of_mem u (by rw [hS]; exact he)
  let ε := PiTensorProduct.constantBaseRingEquiv V ℂ
  have hε : ∀ t, t = ε t • PiTensorProduct.tprod ℂ fun _ : V ↦ (1 : ℂ) := fun t ↦ by
    refine ε.injective ?_
    rw [map_smul, PiTensorProduct.constantBaseRingEquiv_tprod, Finset.prod_const_one, smul_eq_mul,
      mul_one]
  let C : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D₂) →ₗ[ℂ] ⨂[ℂ] _ : E, Space D₂ :=
    (TensorProduct.lid ℂ _).toLinearMap ∘ₗ ε.toLinearMap.rTensor _
  let F : Space D₂ := linkSlice D₂ o c (C ψ)
  have hF : ∀ g, F.val g = ε (value (Function.update o c g) ψ) := fun g ↦ by
    have h1 : ∀ (u : E → specialUnitaryGroup (Fin 2) ℂ) y,
        linkEval u (C y) = ε (value u y) := fun u y ↦ by
      induction y with
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul n l =>
        rw [show C (n ⊗ₜ l) = ε n • l from TensorProduct.lid_tmul l (ε n), map_smul,
          value_tmul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    exact (linkSlice_apply _ _ _ _).trans (h1 _ _)
  have hclass : ∀ g g', IsConj g g' → F.val g = F.val g' := fun g g' h ↦ by
    obtain ⟨k, rfl⟩ := isConj_iff.mp h
    rw [hF, hF, hinv (fun _ ↦ k⁻¹)]
    congr 3
    funext e
    by_cases he : e = c
    · subst he
      rw [Function.update_self, Function.update_self, inv_inv]
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      simp [o]
  -- the characters of the loop
  have htr : ∀ J u, (spinCharacter J).val (p.holonomy u) = (spinCharacter J).val (ℓ u) :=
    fun J u ↦ by
      have h1 := p.holonomy_conj (fun v ↦ S.transport u v) u
      have h2 : (fun e ↦ S.transport u (Λ.src e) * u e * (S.transport u (Λ.dst e))⁻¹) =
          Function.update o c (ℓ u) := by
        rw [← hext]
        funext e
        rw [Pi.inv_apply, Pi.inv_apply, inv_inv]
      rw [h2] at h1
      have h3 : (D₂ (p.holonomy u)).trace =
          (D₂ (p.holonomy (Function.update o c (ℓ u)))).trace := by
        rw [h1, map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left]
      rw [spinCharacter_apply, spinCharacter_apply, h3]
      congr 1
      obtain ⟨a, b, hab⟩ := p.exists_holonomy_update o hp hc
      have hone : p.holonomy (Function.update o c 1) = 1 := by
        rw [show (1 : specialUnitaryGroup (Fin 2) ℂ) = o c from rfl, Function.update_eq_self]
        exact Lattice.Path.holonomy_one p
      have hba : b * a = 1 := by
        have h4 : a * b = 1 := by
          rcases hab with h | h
          · rw [← hone, h, mul_one]
          · rw [← hone, h, inv_one, mul_one]
        rw [← mul_eq_one_iff_inv_eq.mp h4, inv_mul_cancel]
      rcases hab with h | h
      · rw [h, mul_assoc, map_mul, Matrix.trace_mul_comm, ← map_mul, mul_assoc, hba, mul_one]
      · rw [h, mul_assoc, map_mul, Matrix.trace_mul_comm, ← map_mul, mul_assoc, hba, mul_one,
          trace_specialUnitaryHom_inv]
  have key : ∀ f ∈ Submodule.span ℂ (Set.range spinCharacter),
      ∃ y ∈ Submodule.span ℂ (Set.range (loopState (Λ := Λ) (noMatter V D₂) p fun _ ↦ 1)),
        ∀ u, value u y = f.val (ℓ u) • PiTensorProduct.tprod ℂ fun _ : V ↦ (1 : ℂ) :=
    fun f hf ↦ by
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨J, rfl⟩ := hf
        exact ⟨_, Submodule.subset_span ⟨J, rfl⟩, fun u ↦ by rw [value_loopState, htr]⟩
      | zero => exact ⟨0, Submodule.zero_mem _, fun u ↦ by
        rw [map_zero]
        exact (zero_smul ℂ _).symm⟩
      | add f f' _ _ hf hf' =>
        obtain ⟨y, hy, h1⟩ := hf
        obtain ⟨y', hy', h2⟩ := hf'
        exact ⟨_, Submodule.add_mem _ hy hy', fun u ↦ by
          rw [map_add, h1, h2, ← add_smul, RepFunctions.add_apply]⟩
      | smul r f _ hf =>
        obtain ⟨y, hy, h1⟩ := hf
        exact ⟨_, Submodule.smul_mem _ r hy, fun u ↦ by
          rw [map_smul, h1, smul_smul]; rfl⟩
  obtain ⟨y, hy, h1⟩ := key F (mem_span_spinCharacter hclass)
  have h2 : ψ = y := value_ext fun u ↦ by
    rw [h1, hF, hinv ((S.transport u)⁻¹), hext]
    exact hε _
  rwa [h2]

/-! ### The orthonormal basis of the physical Hilbert space -/

section Hilbert

variable (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

/-- The gauge-invariant algebraic state `ψ_J`. -/
def physicalLoopState (J : ℕ) : (system Λ (noMatter V D₂)).physical :=
  ⟨loopState (noMatter V D₂) p (fun _ ↦ 1) J, loopState_mem_physical p J⟩

/-- The states `ψ_J` as vectors of the physical Hilbert space are orthonormal. -/
theorem orthonormal_loopState (hp : p.links.card = p.length) (hne : p.links.Nonempty) :
    Orthonormal ℂ fun J ↦ toPhysicalL2 Λ (noMatterBasis V) μ continuous_specialUnitaryHom
      (noMatter V D₂) (physicalLoopState p J) := by
  classical
  rw [orthonormal_iff_ite]
  intro J K
  rw [Submodule.coe_inner, coe_toPhysicalL2, coe_toPhysicalL2, inner_stateL2]
  exact latticeInner_loopState p μ hp hne J K

/-- **The states `ψ_J` as a basis of the gauge-invariant algebraic states.** -/
def loopBasis : Module.Basis ℕ ℂ (system Λ (noMatter V D₂)).physical :=
  Module.Basis.mk (v := physicalLoopState p)
    (by
      have : IsProbabilityMeasure (Measure.haarMeasure
          (⊤ : TopologicalSpace.PositiveCompacts (specialUnitaryGroup (Fin 2) ℂ))) :=
        ⟨by simpa using Measure.haarMeasure_self (G := specialUnitaryGroup (Fin 2) ℂ) (K₀ := ⊤)⟩
      exact (orthonormal_loopState p (Measure.haarMeasure ⊤) hp ⟨c, hc⟩).linearIndependent.of_comp
        (toPhysicalL2 Λ (noMatterBasis V) _ continuous_specialUnitaryHom (noMatter V D₂)))
    (by
      rintro ⟨ψ, hψ⟩ -
      have h1 := mem_span_loopState S hS p hp hc hψ
      have h2 : Set.range (loopState (Λ := Λ) (noMatter V D₂) p fun _ ↦ 1) =
          (system Λ (noMatter V D₂)).physical.subtype '' Set.range (physicalLoopState p) := by
        rw [← Set.range_comp]
        rfl
      rw [h2, ← Submodule.map_span] at h1
      obtain ⟨y, hy, hy'⟩ := h1
      rwa [show (⟨ψ, hψ⟩ : (system Λ (noMatter V D₂)).physical) = y from Subtype.ext hy'.symm])

@[simp]
theorem loopBasis_apply (J : ℕ) : loopBasis S hS p hp hc J = physicalLoopState p J := by
  rw [loopBasis, Module.Basis.mk_apply]

/-- **The characters of all spins as an orthonormal basis of the physical Hilbert space** of all
gauge-invariant vectors of `L²(SU(2)^E)`. -/
def loopHilbertBasis : HilbertBasis ℕ ℂ
    (physicalStateL2 (noMatterBasis V) μ Λ (noMatter V D₂)) :=
  HilbertBasis.mk (orthonormal_loopState p μ hp ⟨c, hc⟩) (by
    have h1 := (denseRange_toStateSpace (noMatterBasis V) μ continuous_specialUnitaryHom
      (system Λ (noMatter V D₂)).physical)
    have h2 : DenseRange (toPhysicalL2 Λ (noMatterBasis V) μ continuous_specialUnitaryHom
        (noMatter V D₂)) :=
      physicalL2_of_stateSpace (bM := noMatterBasis V) (μ := μ) (hD := continuous_specialUnitaryHom)
        (matter := noMatter V D₂) specialUnitaryHom_mem specialUnitaryHom_injective
        (P := fun _ J ↦ DenseRange J) h1
    have h3 : Submodule.span ℂ (Set.range fun J ↦ toPhysicalL2 Λ (noMatterBasis V) μ
        continuous_specialUnitaryHom (noMatter V D₂) (physicalLoopState p J)) =
          LinearMap.range (toPhysicalL2 Λ (noMatterBasis V) μ continuous_specialUnitaryHom
            (noMatter V D₂)) := by
      have h4 : Set.range (physicalLoopState p) = Set.range (loopBasis S hS p hp hc) :=
        congrArg Set.range (funext fun J ↦ (loopBasis_apply S hS p hp hc J).symm)
      rw [show (fun J ↦ toPhysicalL2 Λ (noMatterBasis V) μ continuous_specialUnitaryHom
        (noMatter V D₂) (physicalLoopState p J)) = toPhysicalL2 Λ (noMatterBasis V) μ
          continuous_specialUnitaryHom (noMatter V D₂) ∘ physicalLoopState p from rfl,
        Set.range_comp, h4, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top]
    rw [h3]
    exact fun y _ ↦ h2 y)

theorem loopHilbertBasis_apply (J : ℕ) : loopHilbertBasis S hS p hp hc μ J =
    toPhysicalL2 Λ (noMatterBasis V) μ continuous_specialUnitaryHom (noMatter V D₂)
      (physicalLoopState p J) := by
  rw [loopHilbertBasis, HilbertBasis.coe_mk]

end Hilbert

/-! ### The Hamiltonian -/

section Hamiltonian

variable {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D₂} (β : ℂ)

omit [Fintype V] [Fintype E] in
/-- The magnetic term of one plaquette for `SU(2)` is `2 Re β` times the Wilson loop. -/
theorem magnetic_onePlaquette [Finite E] (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D₂)) :
    magnetic Λ (noMatter V D₂) (fun _ : Unit ↦ β) (fun _ ↦ ⟨x, p⟩) ψ =
      ((2 * β.re : ℝ) : ℂ) • (system Λ (noMatter V D₂)).wilsonLoop p ψ := by
  rw [magnetic, Fintype.sum_unique, wilsonLoop_reverse_eq, ← add_smul, LinearMap.smul_apply]
  congr 1
  exact (Complex.add_conj β)

variable [DecidableEq ι] (hT : IsColourBasis T) (a : E → ℝ)

omit [Fintype V] in
include hT hp in
/-- **The Hamiltonian in the basis of the characters**: `H ψ_0 = b ψ_1`, with `b = 2 Re β`. -/
theorem couplingHamiltonian_loopState_zero :
    couplingHamiltonian Λ (noMatter V D₂) T a (fun _ : Unit ↦ β) (fun _ ↦ ⟨x, p⟩)
        (loopState (noMatter V D₂) p (fun _ ↦ 1) 0) =
      ((2 * β.re : ℝ) : ℂ) • loopState (noMatter V D₂) p (fun _ ↦ 1) 1 := by
  refine (congrArg₂ (· + ·) (electric_loopState (noMatter V D₂) p (fun _ ↦ 1) hT hp a 0)
    (magnetic_onePlaquette p β _)).trans ?_
  rw [wilsonLoop_loopState_zero]
  simp

omit [Fintype V] in
include hT hp in
/-- **The Hamiltonian in the basis of the characters**: a tridiagonal matrix,
`H ψ_J = (A / 4) J (J + 2) ψ_J + b (ψ_{J+1} + ψ_{J-1})`, with the sum `A` of the electric couplings
of the plaquette and `b = 2 Re β`. -/
theorem couplingHamiltonian_loopState_succ (J : ℕ) :
    couplingHamiltonian Λ (noMatter V D₂) T a (fun _ : Unit ↦ β) (fun _ ↦ ⟨x, p⟩)
        (loopState (noMatter V D₂) p (fun _ ↦ 1) (J + 1)) =
      (((∑ e ∈ p.links, a e) / 4 * ((J + 1) * (J + 3)) : ℝ) : ℂ) •
          loopState (noMatter V D₂) p (fun _ ↦ 1) (J + 1) +
        ((2 * β.re : ℝ) : ℂ) • (loopState (noMatter V D₂) p (fun _ ↦ 1) (J + 2) +
          loopState (noMatter V D₂) p (fun _ ↦ 1) J) := by
  refine (congrArg₂ (· + ·) (electric_loopState (noMatter V D₂) p (fun _ ↦ 1) hT hp a (J + 1))
    (magnetic_onePlaquette p β _)).trans ?_
  rw [wilsonLoop_loopState_succ, show (((J + 1 : ℕ) : ℝ) + 2) = J + 3 by push_cast; ring,
    Nat.cast_add_one]

variable (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

/-- **The self-adjoint Hamiltonian of one plaquette** `H = Σ_e a_e E_e² + β Tr U_p + β̄ Tr U_p†` on
the Hilbert space of all gauge-invariant vectors of `L²(SU(2)^E)`. -/
def onePlaquetteOperator : physicalStateL2 (noMatterBasis V) μ Λ (noMatter V D₂) →ₗ.[ℂ]
    physicalStateL2 (noMatterBasis V) μ Λ (noMatter V D₂) :=
  physicalOperatorL2 (noMatterBasis V) μ continuous_specialUnitaryHom (noMatter V D₂)
    (couplingHamiltonian Λ (noMatter V D₂) T a (fun _ : Unit ↦ β) fun _ ↦ ⟨x, p⟩)
    (couplingHamiltonian_mem_physical (noMatter V D₂) hT a (fun _ : Unit ↦ β) fun _ ↦ ⟨x, p⟩)

variable {a} (ha : ∀ e, 0 < a e)
  (hstrong : 20 * π * |2 * β.re| ≤ ∑ e ∈ p.links, a e)

include S hS hp hc ha hstrong in
/-- **All energies of one `SU(2)` plaquette at strong coupling.** Let `A > 0` be the sum of the
electric couplings of the links of the plaquette and `b = 2 Re β`. At strong coupling,
`20 π |b| ≤ A`, the self-adjoint Hamiltonian has an orthonormal basis of eigenvectors
`v_0, v_1, …` with the energies `E_0 < E_1 < ⋯` and `|E_J - (A / 4) J (J + 2)| ≤ 80 π b² / A` for
all `J`; its spectrum is the set of the `E_J`, and every eigenvector is a multiple of one `v_J`. -/
theorem exists_hilbertBasis_onePlaquette :
    ∃ (v : HilbertBasis ℕ ℂ (physicalStateL2 (noMatterBasis V) μ Λ (noMatter V D₂))) (W : ℕ → ℝ),
      (∀ J, (v J, (W J : ℂ) • v J) ∈ (onePlaquetteOperator p β hT a μ).graph) ∧ StrictMono W ∧
      (∀ J : ℕ, |W J - (∑ e ∈ p.links, a e) / 4 * (J * (J + 2))| ≤
        80 * π * (2 * β.re) ^ 2 / ∑ e ∈ p.links, a e) ∧
      spectrumSet (onePlaquetteOperator p β hT a μ) = Set.range (fun J ↦ (W J : ℂ)) ∧
      ∀ y ≠ 0, ∀ z : ℂ, (y, z • y) ∈ (onePlaquetteOperator p β hT a μ).graph →
        ∃ J, z = W J ∧ ∃ r : ℂ, y = r • v J := by
  set A := ∑ e ∈ p.links, a e with hA
  have hA0 : 0 < A := Finset.sum_pos (fun e _ ↦ ha e) ⟨c, hc⟩
  let P := system Λ (noMatter V D₂)
  let L := toPhysicalL2 Λ (noMatterBasis V) μ continuous_specialUnitaryHom (noMatter V D₂)
  let N := stateL2 (E := E) (noMatterBasis V) μ continuous_specialUnitaryHom
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_physicalL2 (Λ := Λ) (noMatterBasis V) μ
    (hD := continuous_specialUnitaryHom) (noMatter V D₂) specialUnitaryHom_mem
    specialUnitaryHom_injective hT ha (fun _ : Unit ↦ β) fun _ ↦ ⟨x, p⟩
  let B : Module.End ℂ P.physical :=
    (((2 * β.re : ℝ) : ℂ) • P.wilsonLoop p).restrict fun ψ hψ ↦
      Submodule.smul_mem _ _ (wilsonLoop_mem_physical Λ (noMatter V D₂) p hψ)
  have hb := orthonormal_loopState p μ hp ⟨c, hc⟩
  have hbJ : ∀ J, loopBasis S hS p hp hc J = physicalLoopState p J := loopBasis_apply S hS p hp hc
  have hB0 : B (physicalLoopState p 0) = ((2 * β.re : ℝ) : ℂ) • physicalLoopState p 1 :=
    Subtype.ext (congrArg (((2 * β.re : ℝ) : ℂ) • ·) (wilsonLoop_loopState_zero _ p _))
  have hB1 : ∀ J, B (physicalLoopState p (J + 1)) =
      ((2 * β.re : ℝ) : ℂ) • (physicalLoopState p (J + 2) + physicalLoopState p J) := fun J ↦
    Subtype.ext (congrArg (((2 * β.re : ℝ) : ℂ) • ·) (wilsonLoop_loopState_succ _ p _ J))
  -- the levels
  have hω : ∀ i k : ℕ, i ≠ k → 3 * (A / 4) ≤
      |A / 4 * ((i : ℝ) * (i + 2)) - A / 4 * ((k : ℝ) * (k + 2))| := fun i k hik ↦ by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < A / 4), mul_comm 3]
    exact mul_le_mul_of_nonneg_left (three_le_abs_casimir_sub i k hik) (by positivity)
  obtain ⟨v, W, hv, hW, hle⟩ := h.exists_hilbertBasis_of_simple_levels
    (b := loopBasis S hS p hp hc) (by simpa only [hbJ] using hb)
    (ω := fun J : ℕ ↦ A / 4 * ((J : ℝ) * (J + 2))) (δ := 3 * (A / 4)) (by positivity) hω (A := B)
    (fun J ↦ by
      rw [hbJ]
      refine Subtype.ext ((congrArg₂ (· + ·) (electric_loopState (noMatter V D₂) p (fun _ ↦ 1) hT hp
        a J) (magnetic_onePlaquette p β _)))) (C := |2 * β.re| * 2)
    (fun y ↦ by
      have h1 := norm_stateL2_wilsonLoop_le (noMatterBasis V) μ continuous_specialUnitaryHom
        (noMatter V D₂) specialUnitaryHom_mem p y.val
      rw [Fintype.card_fin, Nat.cast_ofNat] at h1
      change ‖N (((2 * β.re : ℝ) : ℂ) • P.wilsonLoop p y.val)‖ ≤ _ * ‖N y.val‖
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      gcongr)
    (fun y z ↦ by
      rw [Submodule.coe_inner, Submodule.coe_inner]
      change ⟪N (((2 * β.re : ℝ) : ℂ) • P.wilsonLoop p y.val), N z.val⟫_ℂ =
        ⟪N y.val, N (((2 * β.re : ℝ) : ℂ) • P.wilsonLoop p z.val)⟫_ℂ
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_stateL2,
        inner_stateL2, latticeInner_wilsonLoop_comm])
    (by linarith)
  have hmono : StrictMono W := fun i k hik ↦ hW i k (by
    have h1 : (i : ℝ) < k := by exact_mod_cast hik
    have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    nlinarith)
  refine ⟨v, W, hv, hmono, fun J ↦ ?_, h.spectrumSet_closure_eq_range v hv, fun y hy z hz ↦ ?_⟩
  · have h1 := hle J
    have h2 : ⟪L (physicalLoopState p J), L (B (physicalLoopState p J))⟫_ℂ = 0 := by
      cases J with
      | zero =>
        rw [hB0, map_smul, inner_smul_right, hb.2 zero_ne_one, mul_zero]
      | succ J =>
        rw [hB1, map_smul, map_add, inner_smul_right, inner_add_right,
          hb.2 (show J + 1 ≠ J + 2 by omega), hb.2 (show J + 1 ≠ J by omega), add_zero, mul_zero]
    rw [hbJ, h2, Complex.zero_re, sub_zero] at h1
    refine h1.trans_eq ?_
    rw [mul_pow, sq_abs]
    field_simp
    ring
  · obtain ⟨J, hJ, h1⟩ := h.eq_smul_of_mem_graph_closure v hv hy hz
    exact ⟨J, hJ, _, h1 fun i hi ↦ hmono.injective hi⟩

omit ha hstrong in
include S hS hp hc in
/-- **All energies of one `SU(2)` plaquette with `n` links and the electric energy `(g² / 2) E²`.**
At strong coupling, `40 π |b| ≤ n g²` with `b = 2 Re β`, the eigenvalues `E_0 < E_1 < ⋯` satisfy
`|E_J - (n g² / 8) J (J + 2)| ≤ 160 π b² / (n g²)` for all `J`. -/
theorem exists_hilbertBasis_onePlaquette_equal {g2 : ℝ} (hg : 0 < g2)
    (hstrong : 40 * π * |2 * β.re| ≤ p.length * g2) :
    ∃ (v : HilbertBasis ℕ ℂ (physicalStateL2 (noMatterBasis V) μ Λ (noMatter V D₂))) (W : ℕ → ℝ),
      (∀ J, (v J, (W J : ℂ) • v J) ∈
        (onePlaquetteOperator p β hT (fun _ ↦ g2 / 2) μ).graph) ∧ StrictMono W ∧
      (∀ J : ℕ, |W J - p.length * g2 / 8 * (J * (J + 2))| ≤
        160 * π * (2 * β.re) ^ 2 / (p.length * g2)) ∧
      spectrumSet (onePlaquetteOperator p β hT (fun _ ↦ g2 / 2) μ) =
        Set.range (fun J ↦ (W J : ℂ)) := by
  have hA : ∑ _e ∈ p.links, g2 / 2 = p.length * g2 / 2 := by
    rw [Finset.sum_const, hp, nsmul_eq_mul, mul_div_assoc]
  obtain ⟨v, W, h1, h2, h3, h4, -⟩ := exists_hilbertBasis_onePlaquette S hS p hp hc β hT μ
    (a := fun _ ↦ g2 / 2) (fun _ ↦ by positivity) (by rw [hA]; linarith)
  refine ⟨v, W, h1, h2, fun J ↦ ?_, h4⟩
  have h5 := h3 J
  rw [hA] at h5
  convert h5 using 1
  · congr 2
    ring
  · rw [div_div_eq_mul_div]
    ring

end Hamiltonian

end YangMills

end LGT

end
