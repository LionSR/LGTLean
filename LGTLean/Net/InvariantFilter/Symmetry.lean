/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.RegionState
import QICLean.ManyBody.Sites.Twirl
import QICLean.ManyBody.Sites.PairSwap

/-!
# On-site symmetries and the invariant operators of a region

An on-site symmetry of a system of finitely many sites is a set of unitary matrices, closed under
the adjoint, that map the operators on every region to operators on the same region
(`ManyBody.OnsiteSymmetry`). Products `⊗_v u_v` of unitary matrices of the sites are of this kind
(`ManyBody.OnsiteSymmetry.ofProducts`); a gauge transformation is such a product.

For a region `D` the matrices on `D` that commute with the symmetry form a unital `*`-algebra
`𝒜_D` (`ManyBody.OnsiteSymmetry.IsInvariant`), closed under the functional calculus, the
exponential and the inverse. **The state on `D` of an invariant vector belongs to `𝒜_D`**
(`ManyBody.OnsiteSymmetry.IsInvariantVector.regionState`), and an element of `𝒜_D` maps invariant
vectors to invariant vectors. So the entropy estimates of the area law, which apply filters on
regions to the ground state, can be carried out with invariant filters and invariant vectors; see
`LGTLean/Net/InvariantFilter/Stationarity.lean`.

The statements mention no gauge theory and belong in QICLean.
-/

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- **An on-site symmetry**: a set of unitary matrices, closed under the adjoint, that map the
operators on every region to operators on the same region. -/
structure OnsiteSymmetry (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] where
  /-- The unitary matrices of the symmetry. -/
  carrier : Set (Matrix (Config X) (Config X) ℂ)
  conjTranspose_mul_self : ∀ u ∈ carrier, uᴴ * u = 1
  conjTranspose_mem : ∀ u ∈ carrier, uᴴ ∈ carrier
  conj_mem : ∀ u ∈ carrier, ∀ (D : Finset V), ∀ A ∈ supportedOperators X D,
    u * A * uᴴ ∈ supportedOperators X D

namespace OnsiteSymmetry

variable (G : OnsiteSymmetry X) {D : Finset V}

/-- The trivial symmetry. -/
def trivial (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] : OnsiteSymmetry X where
  carrier := ∅
  conjTranspose_mul_self := by simp
  conjTranspose_mem := by simp
  conj_mem := by simp

/-- The symmetry given by a set of products of unitary matrices of the sites. -/
def ofProducts (s : Set (∀ v, Matrix (X v) (X v) ℂ)) (hs : ∀ m ∈ s, ∀ v, (m v)ᴴ * m v = 1) :
    OnsiteSymmetry X where
  carrier := {u | ∃ m ∈ s, u = piKronecker m ∨ u = (piKronecker m)ᴴ}
  conjTranspose_mul_self := by
    have h1 : ∀ m ∈ s, (piKronecker m)ᴴ * piKronecker m = 1 := fun m hm ↦ by
      rw [conjTranspose_piKronecker, piKronecker_mul]
      simp only [hs m hm, piKronecker_one]
    rintro u ⟨m, hm, rfl | rfl⟩
    · exact h1 m hm
    · rw [conjTranspose_conjTranspose]
      exact mul_eq_one_comm.1 (h1 m hm)
  conjTranspose_mem := by
    rintro u ⟨m, hm, rfl | rfl⟩
    · exact ⟨m, hm, Or.inr rfl⟩
    · exact ⟨m, hm, Or.inl (conjTranspose_conjTranspose _)⟩
  conj_mem := by
    rintro u ⟨m, hm, rfl | rfl⟩ D A hA
    · exact piKronecker_mul_mul_conjTranspose_mem_supportedOperators
        (fun v _ ↦ mul_eq_one_comm.1 (hs m hm v)) hA
    · rw [conjTranspose_piKronecker]
      exact piKronecker_mul_mul_conjTranspose_mem_supportedOperators
        (fun v _ ↦ by rw [conjTranspose_conjTranspose]; exact hs m hm v) hA

/-- A matrix on the region `D` is invariant if it commutes with the symmetry. These matrices form
the algebra `𝒜_D`. -/
def IsInvariant (D : Finset V) (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) : Prop :=
  ∀ u ∈ G.carrier, Commute u (place D K)

/-- A vector is invariant if the unitary matrices of the symmetry leave it fixed. -/
def IsInvariantVector (ψ : EuclideanSpace ℂ (Config X)) : Prop :=
  ∀ u ∈ G.carrier, toEuclideanLin u ψ = ψ

variable {G} {K K' : Matrix (RegionConfig X D) (RegionConfig X D) ℂ}
  {ψ : EuclideanSpace ℂ (Config X)}

theorem isInvariant_trivial : (trivial X).IsInvariant D K := fun _ h ↦ h.elim

theorem isInvariantVector_trivial : (trivial X).IsInvariantVector ψ := fun _ h ↦ h.elim

theorem mul_conjTranspose_self {u : Matrix (Config X) (Config X) ℂ} (hu : u ∈ G.carrier) :
    u * uᴴ = 1 := mul_eq_one_comm.1 (G.conjTranspose_mul_self u hu)

/-! ### The algebra of the invariant matrices -/

namespace IsInvariant

theorem one : G.IsInvariant D 1 := fun u _ ↦ by rw [place_one]; exact Commute.one_right u

theorem mul (h : G.IsInvariant D K) (h' : G.IsInvariant D K') : G.IsInvariant D (K * K') :=
  fun u hu ↦ by rw [place_mul]; exact (h u hu).mul_right (h' u hu)

theorem add (h : G.IsInvariant D K) (h' : G.IsInvariant D K') : G.IsInvariant D (K + K') :=
  fun u hu ↦ by rw [place_add]; exact (h u hu).add_right (h' u hu)

theorem sub (h : G.IsInvariant D K) (h' : G.IsInvariant D K') : G.IsInvariant D (K - K') :=
  fun u hu ↦ by rw [place_sub]; exact (h u hu).sub_right (h' u hu)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Matrix (RegionConfig X D) (RegionConfig X D) ℂ}
    (h : ∀ i ∈ s, G.IsInvariant D (F i)) : G.IsInvariant D (∑ i ∈ s, F i) := fun u hu ↦ by
  rw [place_sum]
  exact Commute.sum_right _ _ _ fun i hi ↦ h i hi u hu

theorem smul (h : G.IsInvariant D K) (c : ℂ) : G.IsInvariant D (c • K) :=
  fun u hu ↦ by rw [place_smul]; exact (h u hu).smul_right c

theorem conjTranspose (h : G.IsInvariant D K) : G.IsInvariant D Kᴴ := fun u hu ↦ by
  have h1 := (h _ (G.conjTranspose_mem u hu)).eq
  have h2 := congrArg Matrix.conjTranspose h1
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← place_conjTranspose] at h2
  exact h2.symm

theorem cfc (h : G.IsInvariant D K) (hK : K.IsHermitian) (f : ℝ → ℝ) :
    G.IsInvariant D (cfc f K) := fun u hu ↦ by
  rw [← cfc_place D f hK]
  exact ((h u hu).symm.cfc_real f).symm

theorem exp (h : G.IsInvariant D K) : G.IsInvariant D (NormedSpace.exp K) := fun u hu ↦ by
  rw [place_exp]
  exact (h u hu).exp_right

theorem inv (h : G.IsInvariant D K) (hK : IsUnit K.det) : G.IsInvariant D K⁻¹ := fun u hu ↦ by
  have h1 := place_inv_mul_place (D := D) hK
  have h2 := place_mul_place_inv (D := D) hK
  change u * place D K⁻¹ = place D K⁻¹ * u
  calc u * place D K⁻¹ = place D K⁻¹ * (place D K * u) * place D K⁻¹ := by
        rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    _ = place D K⁻¹ * u * (place D K * place D K⁻¹) := by
        rw [← (h u hu).eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.mul_one]

/-- The invariant matrices are a closed set. -/
theorem isClosed : IsClosed {K | G.IsInvariant D K} := by
  have h1 : {K | G.IsInvariant D K} =
      ⋂ u ∈ G.carrier, {K | u * place D K = place D K * u} := by
    ext K
    simp [IsInvariant, Commute, SemiconjBy]
  have h2 : Continuous (place (X := X) D) :=
    (placeHom (X := X) D).toLinearMap.continuous_of_finiteDimensional
  rw [h1]
  exact isClosed_biInter fun u _ ↦
    isClosed_eq (continuous_const.matrix_mul h2) (h2.matrix_mul continuous_const)

/-- An invariant matrix maps invariant vectors to invariant vectors. -/
theorem place_apply (h : G.IsInvariant D K) (hψ : G.IsInvariantVector ψ) :
    G.IsInvariantVector (toEuclideanLin (place D K) ψ) := fun u hu ↦ by
  rw [← toEuclideanLin_mul_apply, (h u hu).eq, toEuclideanLin_mul_apply, hψ u hu]

end IsInvariant

theorem IsInvariantVector.smul (hψ : G.IsInvariantVector ψ) (c : ℂ) :
    G.IsInvariantVector (c • ψ) := fun u hu ↦ by rw [map_smul, hψ u hu]

/-- **The state on a region of an invariant vector is invariant.** -/
theorem IsInvariantVector.regionState (hψ : G.IsInvariantVector ψ) (D : Finset V) :
    G.IsInvariant D (regionState ψ D) := fun u hu ↦ by
  classical
  set ρ := ManyBody.regionState ψ D with hρ
  rcases isEmpty_or_nonempty (Config X) with h0 | ⟨⟨σ₀⟩⟩
  · exact Subsingleton.elim _ _
  have : ∀ v, Nonempty (X v) := fun v ↦ ⟨σ₀ v⟩
  have hu1 := G.conjTranspose_mul_self u hu
  have hu2 := mul_conjTranspose_self hu
  obtain ⟨K', hK'⟩ := exists_eq_place_of_mem_supportedOperators
    (G.conj_mem u hu D _ (place_mem_supportedOperators ρ))
  have h1 : K' = ρ := by
    refine Matrix.ext_iff_trace_mul_right.mpr fun A ↦ ?_
    obtain ⟨A', hA'⟩ := exists_eq_place_of_mem_supportedOperators
      (G.conj_mem _ (G.conjTranspose_mem u hu) D _ (place_mem_supportedOperators A))
    rw [conjTranspose_conjTranspose] at hA'
    have h2 : (ρ * A').trace = (ρ * A).trace := by
      rw [← inner_place, ← inner_place, ← hA', toEuclideanLin_mul_apply, hψ u hu,
        toEuclideanLin_mul_apply, toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, hψ u hu]
    have h3 : (place D (K' * A)).trace = (place D (ρ * A')).trace := by
      rw [place_mul, place_mul, ← hK', ← hA', Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [trace_place, trace_place, h2] at h3
    refine mul_left_cancel₀ (a := (Fintype.card (ComplConfig X D) : ℂ)) ?_ ?_
    · have : Nonempty (ComplConfig X D) := ⟨fun v ↦ σ₀ v⟩
      exact_mod_cast Fintype.card_ne_zero
    · simpa [mul_comm] using h3
  rw [h1] at hK'
  change u * place D ρ = place D ρ * u
  calc u * place D ρ = u * place D ρ * (uᴴ * u) := by rw [hu1, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hK']

end OnsiteSymmetry

end ManyBody
