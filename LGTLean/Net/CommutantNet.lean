/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.QuasiLocal

/-!
# Nets of commutants and their quasi-local C*-algebra

Let `𝔄` be a net of local algebras in a C*-algebra over the finite regions of a set of sites
(`ManyBody.LocalNet`). A region algebra is a commutant if it contains every element that commutes
with everything that commutes with the region (`ManyBody.LocalNet.IsCommutantNet`). In the bounded
operators on a Hilbert space the commutants closed under the adjoint are the von Neumann algebras.

If every region algebra is closed under the adjoint, so is the quasi-local algebra
`ManyBody.LocalNet.quasiLocal`, the norm closure of the union of the region algebras. With the
adjoint it is a C*-algebra, `ManyBody.LocalNet.starQuasiLocal`.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.

## Main definitions

* `ManyBody.LocalNet.IsCommutantNet` — the region algebras are commutants closed under the adjoint.
* `ManyBody.LocalNet.starQuasiLocal` — the quasi-local algebra as a C*-algebra.
-/

noncomputable section

namespace ManyBody

namespace LocalNet

variable {V 𝒜 : Type*} [CStarAlgebra 𝒜] {𝔄 : LocalNet ℂ V 𝒜}

variable (𝔄) in
/-- **The region algebras are commutants** and closed under the adjoint: an element that commutes
with everything that commutes with `𝔄.region Y` is localized in `Y`. -/
structure IsCommutantNet : Prop where
  /-- the adjoint of a local operator is local -/
  star_mem : ∀ ⦃Y : Finset V⦄ ⦃A : 𝒜⦄, A ∈ 𝔄.region Y → star A ∈ 𝔄.region Y
  /-- the double commutant of a region algebra is the region algebra -/
  mem_of_commute : ∀ ⦃Y : Finset V⦄ ⦃A : 𝒜⦄,
    (∀ C, (∀ B ∈ 𝔄.region Y, Commute C B) → Commute C A) → A ∈ 𝔄.region Y

/-- The commutants of sets closed under the adjoint. -/
theorem IsCommutantNet.of_centralizer {M : Finset V → Set 𝒜}
    (hM : ∀ Y A, A ∈ 𝔄.region Y ↔ ∀ C ∈ M Y, Commute C A) (hs : ∀ Y, ∀ C ∈ M Y, star C ∈ M Y) :
    𝔄.IsCommutantNet where
  star_mem Y A hA := (hM Y _).2 fun C hC ↦ by
    simpa using ((hM Y A).1 hA _ (hs Y C hC)).star_star
  mem_of_commute Y A hA := (hM Y A).2 fun C hC ↦ hA C fun B hB ↦ (hM Y B).1 hB C hC

variable (h : 𝔄.IsCommutantNet)

/-- **The quasi-local algebra as a C*-algebra**: the closure `ManyBody.LocalNet.quasiLocal` of the
union of the region algebras, which contains the adjoints of its elements. -/
def starQuasiLocal : StarSubalgebra ℂ 𝒜 where
  toSubalgebra := 𝔄.quasiLocal
  star_mem' {A} hA := by
    change A ∈ (𝔄.quasiLocal : Set 𝒜) at hA
    change star A ∈ (𝔄.quasiLocal : Set 𝒜)
    rw [coe_quasiLocal] at hA ⊢
    refine map_mem_closure continuous_star hA fun B hB ↦ ?_
    obtain ⟨Y, hB⟩ := Set.mem_iUnion.1 hB
    exact Set.mem_iUnion.2 ⟨Y, h.star_mem hB⟩

theorem isClosed_starQuasiLocal : IsClosed (starQuasiLocal h : Set 𝒜) :=
  𝔄.isClosed_quasiLocal

instance : CStarAlgebra (starQuasiLocal h) :=
  StarSubalgebra.cstarAlgebra _ (h_closed := isClosed_starQuasiLocal h)

theorem mem_starQuasiLocal_of_mem_region {Y : Finset V} {A : 𝒜} (hA : A ∈ 𝔄.region Y) :
    A ∈ starQuasiLocal h :=
  𝔄.region_le_quasiLocal Y hA

theorem coe_starQuasiLocal :
    (starQuasiLocal h : Set 𝒜) = closure {A | ∃ Y, A ∈ 𝔄.region Y} := by
  change (𝔄.quasiLocal : Set 𝒜) = _
  rw [coe_quasiLocal]
  congr 1
  ext A
  simp

/-- A continuous map that sends the local operators into the quasi-local algebra maps this algebra
into itself. -/
theorem map_mem_starQuasiLocal {f : 𝒜 → 𝒜} (hf : Continuous f)
    (hloc : ∀ Y, ∀ B ∈ 𝔄.region Y, f B ∈ starQuasiLocal h) {A : 𝒜} (hA : A ∈ starQuasiLocal h) :
    f A ∈ starQuasiLocal h := by
  have h1 : A ∈ (starQuasiLocal h : Set 𝒜) := hA
  rw [coe_starQuasiLocal] at h1
  exact (isClosed_starQuasiLocal h).closure_subset
    (map_mem_closure hf h1 fun B ⟨Y, hB⟩ ↦ hloc Y B hB)

/-- An element of the quasi-local algebra is approximated by local operators. -/
theorem exists_norm_sub_lt {A : 𝒜} (hA : A ∈ starQuasiLocal h) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, ∃ B ∈ 𝔄.region Y, ‖A - B‖ < ε := by
  have h1 : A ∈ (starQuasiLocal h : Set 𝒜) := hA
  rw [coe_starQuasiLocal] at h1
  obtain ⟨B, ⟨Y, hB⟩, hAB⟩ := Metric.mem_closure_iff.1 h1 ε hε
  exact ⟨Y, B, hB, by rwa [← dist_eq_norm]⟩

end LocalNet

end ManyBody
