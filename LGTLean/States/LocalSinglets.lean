/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Algebra.Kronecker.PiKroneckerRange
import QICLean.Algebra.Module.CommonFixedSubmodule
import QICLean.ManyBody.Sites.Product.ProductVector

/-!
# A vector with a local symmetry is a product of singlets

Proposition `prop:Singlets` of Kull, Molnár, Zohar and Cirac: if a vector `ψ ∈ ℋ^{⊗N}` is
invariant under `Θ(g₁) ⊗ ⋯ ⊗ Θ(g_N)` for all `g₁, …, g_N`, then `ψ ∈ ℋ₀^{⊗N}`, where `ℋ₀ ⊆ ℋ`
is the subspace on which every `Θ(g)` acts trivially. No matrix product structure enters.

The subspace `ℋ₀^{⊗N}` of the vectors on the configurations is the span of the product vectors
`φ₁ ⊗ ⋯ ⊗ φ_N` with every `φ_k ∈ ℋ₀` (`QuantumCircuit.productSubmodule`). A vector lies in such a
span exactly when each of its one-site slices `s ↦ ψ(τ[v ↦ s])` lies in the subspace at that
site (`QuantumCircuit.mem_productSubmodule_iff`), the description of a tensor product of
subspaces as an intersection; the proof writes the span as the range of a Kronecker product of
projections (`Matrix.mem_range_mulVecLin_piKronecker_iff`). A local symmetry fixes every slice,
since `Θ(g)` acts at one site when the other group elements are the identity.

The proof differs from the source's (lines 1623–1637), which writes `ψ` in a basis adapted to a
decomposition of `Θ` into irreducible representations; the slice description needs no such
decomposition, so `G` may be any monoid and `Θ` any homomorphism into the matrices, neither
finite nor compact, nor unitary (the source's `G` is a finite group or a compact Lie group,
line 446, and its representations are unitary, line 463). The converse also holds
(`LGT.MPS.local_invariant_iff_mem_productSubmodule`).

`QuantumCircuit.productSubmodule` and `QuantumCircuit.mem_productSubmodule_iff` mention no gauge
theory; they belong in QICLean next to `QuantumCircuit.productVector`
(`QICLean/ManyBody/Sites/Product/ProductVector.lean`) and move there with the next QICLean pin.

Source: arXiv:1708.00362v2, Proposition `prop:Singlets` (line 747, proof at lines 1623–1637),
Definition `def:OneDofSymm` (line 615).

## Main results

* `QuantumCircuit.productSubmodule` — the span `⊗_v W_v` of the product vectors with factors in
  given subspaces.
* `QuantumCircuit.mem_productSubmodule_iff` — membership in `⊗_v W_v` through the one-site
  slices.
* `LGT.MPS.mem_productSubmodule_of_local_invariant` — Proposition `prop:Singlets`.
* `LGT.MPS.local_invariant_iff_mem_productSubmodule` — with its converse.
-/

open Matrix ManyBody

namespace QuantumCircuit

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}

/-- The tensor product `⊗_v W_v` of subspaces `W_v` of the one-site vectors, as a subspace of
the vectors on the configurations: the span of the product vectors `⊗_v φ_v` with every
`φ_v ∈ W_v`. For the sites `Fin N` and one subspace `ℋ₀` this is `ℋ₀^{⊗N}`. Source:
arXiv:1708.00362v2, line 752 (the subspace `ℋ₀^{⊗N}` of Proposition `prop:Singlets`). -/
noncomputable def productSubmodule (W : (v : V) → Submodule ℂ (X v → ℂ)) :
    Submodule ℂ (Config X → ℂ) :=
  Submodule.span ℂ {ψ | ∃ φ : (v : V) → X v → ℂ, (∀ v, φ v ∈ W v) ∧ productVector φ = ψ}

/-- The one-site slices of a product vector are multiples of its factor at that site. -/
theorem slice_productVector_mem {W : (v : V) → Submodule ℂ (X v → ℂ)}
    {φ : (v : V) → X v → ℂ} (hφ : ∀ v, φ v ∈ W v) (v : V) (τ : Config X) :
    (fun s ↦ productVector φ (Function.update τ v s)) ∈ W v := by
  have h : (fun s ↦ productVector φ (Function.update τ v s)) =
      (∏ w ∈ Finset.univ.erase v, φ w (τ w)) • φ v := by
    funext s
    simp only [productVector, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun w hw ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  rw [h]
  exact Submodule.smul_mem _ _ (hφ v)

/-- **Tensor products of subspaces through slices.** A vector on the configurations lies in
`⊗_v W_v` exactly when each of its one-site slices `s ↦ ψ(τ[v ↦ s])` lies in `W_v`, for every
site `v` and all values `τ` at the other sites. -/
theorem mem_productSubmodule_iff [∀ v, Finite (X v)] (W : (v : V) → Submodule ℂ (X v → ℂ))
    (ψ : Config X → ℂ) :
    ψ ∈ productSubmodule W ↔ ∀ v τ, (fun s ↦ ψ (Function.update τ v s)) ∈ W v := by
  classical
  let := fun v ↦ Fintype.ofFinite (X v)
  constructor
  · intro hψ
    let S : Submodule ℂ (Config X → ℂ) :=
      ⨅ v, ⨅ τ : Config X, (W v).comap (LinearMap.funLeft ℂ ℂ (Function.update τ v))
    have hle : productSubmodule W ≤ S := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨φ, hφ, rfl⟩
      simp only [SetLike.mem_coe, S, Submodule.mem_iInf, Submodule.mem_comap]
      exact fun v τ ↦ slice_productVector_mem hφ v τ
    have := hle hψ
    simp only [S, Submodule.mem_iInf, Submodule.mem_comap] at this
    exact this
  · intro hψ
    have hC (v : V) := Submodule.exists_isCompl (W v)
    choose C hC using hC
    let F : (v : V) → Matrix (X v) (X v) ℂ :=
      fun v ↦ LinearMap.toMatrix' ((W v).projection (C v) (hC v))
    have hF (v : V) : LinearMap.range (F v).mulVecLin = W v := by
      rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', Submodule.range_projection]
    obtain ⟨χ, rfl⟩ := (mem_range_mulVecLin_piKronecker_iff F ψ).2 fun v τ ↦ (hF v) ▸ hψ v τ
    have hχ : χ = ∑ σ : Config X, χ σ • productVector fun v ↦ Pi.single (σ v) (1 : ℂ) := by
      funext τ
      simp [productVector_single, Finset.sum_apply, Pi.single_apply]
    rw [Matrix.mulVecLin_apply, hχ, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    rw [Matrix.mulVec_smul, piKronecker_mulVec_productVector]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun v ↦ ?_, rfl⟩)
    rw [← hF v]
    exact ⟨_, rfl⟩

end QuantumCircuit

namespace LGT

namespace MPS

open QuantumCircuit

variable {G : Type*} [Monoid G] {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
  [DecidableEq α]

/-- The fixed subspace `ℋ₀ = {v : Θ(g) v = v for all g}` of a family of matrices. Source:
arXiv:1708.00362v2, line 752. -/
abbrev fixedSubmodule (Θ : G → Matrix α α ℂ) : Submodule ℂ (α → ℂ) :=
  LinearMap.commonFixedSubmodule fun g ↦ (Θ g).mulVecLin

/-- A local symmetry acts at one site: if `Θ(g₁) ⊗ ⋯ ⊗ Θ(g_N)` fixes `ψ` for all `g₁, …, g_N`,
then every one-site slice of `ψ` lies in the fixed subspace of `Θ`. -/
theorem slice_mem_fixedSubmodule_of_local_invariant (Θ : G →* Matrix α α ℂ) (ψ : (V → α) → ℂ)
    (h : ∀ g : V → G, piKronecker (fun k ↦ Θ (g k)) *ᵥ ψ = ψ) (v : V) (τ : V → α) :
    (fun s ↦ ψ (Function.update τ v s)) ∈ fixedSubmodule Θ := by
  rw [LinearMap.mem_commonFixedSubmodule_iff]
  intro g
  have hg : (fun k ↦ Θ (Function.update (1 : V → G) v g k)) =
      Function.update (fun _ ↦ (1 : Matrix α α ℂ)) v (Θ g) := by
    funext k
    by_cases hk : k = v
    · subst k
      simp
    · simp [hk]
  funext s
  have := congr_fun (h (Function.update 1 v g)) (Function.update τ v s)
  rw [hg, piKronecker_update_one_mulVec_apply] at this
  simp only [Function.update_idem, Function.update_self] at this
  rw [Matrix.mulVecLin_apply]
  exact this

/-- **Proposition `prop:Singlets`.** If `Θ(g₁) ⊗ ⋯ ⊗ Θ(g_N)` fixes a vector `ψ ∈ ℋ^{⊗N}` for
all `g₁, …, g_N`, then `ψ ∈ ℋ₀^{⊗N}`, where `ℋ₀` is the subspace on which every `Θ(g)` acts
trivially. `G` is any monoid and `Θ` any homomorphism to the matrices; the sites form any finite
type. Source: arXiv:1708.00362v2, `prop:Singlets`, line 747 (proof at lines 1623–1637). -/
theorem mem_productSubmodule_of_local_invariant (Θ : G →* Matrix α α ℂ) (ψ : (V → α) → ℂ)
    (h : ∀ g : V → G, piKronecker (fun k ↦ Θ (g k)) *ᵥ ψ = ψ) :
    ψ ∈ productSubmodule (X := fun _ : V ↦ α) fun _ ↦ fixedSubmodule Θ :=
  (mem_productSubmodule_iff _ ψ).2 (slice_mem_fixedSubmodule_of_local_invariant Θ ψ h)

/-- **Proposition `prop:Singlets` with its converse.** A vector `ψ ∈ ℋ^{⊗N}` is fixed by
`Θ(g₁) ⊗ ⋯ ⊗ Θ(g_N)` for all `g₁, …, g_N` exactly when `ψ ∈ ℋ₀^{⊗N}`. Source:
arXiv:1708.00362v2, `prop:Singlets`, line 747. -/
theorem local_invariant_iff_mem_productSubmodule (Θ : G →* Matrix α α ℂ) (ψ : (V → α) → ℂ) :
    (∀ g : V → G, piKronecker (fun k ↦ Θ (g k)) *ᵥ ψ = ψ) ↔
      ψ ∈ productSubmodule (X := fun _ : V ↦ α) fun _ ↦ fixedSubmodule Θ := by
  refine ⟨mem_productSubmodule_of_local_invariant Θ ψ, fun hψ g ↦ ?_⟩
  rw [mem_productSubmodule_iff] at hψ
  refine piKronecker_mulVec_eq_self_of_slice _ ψ fun v τ ↦ ?_
  have := (LinearMap.mem_commonFixedSubmodule_iff.1 (hψ v τ)) (g v)
  rwa [Matrix.mulVecLin_apply] at this

end MPS

end LGT
