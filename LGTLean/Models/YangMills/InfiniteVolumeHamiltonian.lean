/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InfiniteVolumeGap
import LGTLean.Net.GNSHamiltonian

/-!
# The Hamiltonian of the infinite lattice at strong coupling

The vacuum `ω` of the Yang–Mills Hamiltonian on `ℤ^d` at strong coupling is a state on the
C*-algebra of the quasi-local operators (`LGT.YangMills.IsLinkBasis.infiniteVolumeFunctional`). The
Gelfand–Naimark–Segal construction gives the Hilbert space of the infinite lattice, with the vacuum
vector `Ω`, and the quasi-local operators act on it with `ω(X) = ⟨Ω, X Ω⟩`. We define the
Hamiltonian there by

  `H O Ω = [H, O] Ω`

for the local operators `O` with a bounded commutator
(`LGT.YangMills.IsLinkBasis.infiniteVolumeHamiltonian`), and prove for `160 e N (d - 1) |β| ≤ ρ c a`
with `ρ < 1`:

* it is well defined, densely defined and symmetric
  (`LGT.YangMills.IsLinkBasis.isSymmetricRelation_localCommutators`);
* `H Ω = 0` (`LGT.YangMills.IsLinkBasis.infiniteVolumeHamiltonian_vacuum`);
* **the mass gap** (`LGT.YangMills.IsLinkBasis.infiniteVolumeHamiltonian_gap`): for `x` in its
  domain

  `(4/5) c a (‖x‖² - |⟨Ω, x⟩|²) ≤ ⟨x, H x⟩`,

  so that `H` is positive, and `H x = 0` only for the multiples of `Ω`
  (`LGT.YangMills.IsLinkBasis.mem_span_vacuum_of_infiniteVolumeHamiltonian_eq_zero`).

The domain is that of the vectors `O Ω`. The dynamics of the quasi-local operators and the spectral
gap of its generator are in `LGTLean/Models/YangMills/InfiniteVolumeDynamics.lean`; that `H` is
essentially self-adjoint on this domain is in `LGTLean/Models/YangMills/InfiniteVolumeCore.lean`. The
gap holds on all these vectors, in particular on those of the gauge-invariant operators. The lattice
spacing is fixed.
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace ManyBody

/-- **The C*-algebra of the quasi-local operators** on `ℓ²(𝔼 → κ)`. -/
def quasiLocalStarAlgebra (𝔼 κ : Type*) : StarSubalgebra ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  { (configNet 𝔼 κ).quasiLocal with star_mem' := star_mem_configNet_quasiLocal }

variable {𝔼 κ : Type*}

theorem mem_quasiLocalStarAlgebra {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} :
    X ∈ quasiLocalStarAlgebra 𝔼 κ ↔ X ∈ (configNet 𝔼 κ).quasiLocal :=
  Iff.rfl

instance isClosed_quasiLocalStarAlgebra : IsClosed
    (quasiLocalStarAlgebra 𝔼 κ : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) :=
  (configNet 𝔼 κ).isClosed_quasiLocal

/-- The order of a C*-algebra: the positive elements are the `X* X`. -/
instance (priority := high) : PartialOrder (quasiLocalStarAlgebra 𝔼 κ) :=
  CStarAlgebra.spectralOrder _

instance (priority := high) : StarOrderedRing (quasiLocalStarAlgebra 𝔼 κ) :=
  CStarAlgebra.spectralOrderedRing _

end ManyBody

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ} {a : ℝ} {β : ℂ} {ρ : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

variable (d a β) in
/-- **The commutators of the Hamiltonian on `ℤ^d`**: the pairs `(O, [H, O])` of local bounded
operators. -/
def IsLinkBasis.localCommutators : Submodule ℂ
    (quasiLocalStarAlgebra (IntLink d) κ × quasiLocalStarAlgebra (IntLink d) κ) where
  carrier := {p | hb.IsLocalCommutator a β p.1.val p.2.val}
  add_mem' := fun hp hq ↦ hp.add hq
  zero_mem' := by
    refine ⟨∅, zero_mem _, 0, fun x y ↦ ?_, ?_⟩
    · change (0 : ℂ) = _ * 0
      rw [mul_zero]
    · change (0 : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ) = _
      simp
  smul_mem' := fun r _ hp ↦ hp.smul r

variable (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)

include hb hs in
theorem IsLinkBasis.infiniteVolumeState_one : infiniteVolumeState T b o a β (d := d) 1 = 1 := by
  classical
  obtain ⟨φ, h, h1, -⟩ := hb.exists_state_quasiLocal hs
  rw [← h1, h]
  rfl

/-- **The vacuum in infinite volume** as a positive functional on the C*-algebra of the quasi-local
operators. -/
def IsLinkBasis.infiniteVolumeFunctional : quasiLocalStarAlgebra (IntLink d) κ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun X ↦ infiniteVolumeState T b o a β X.val
      map_add' := fun X Y ↦ by
        classical exact hb.infiniteVolumeState_add hs X.property Y.property
      map_smul' := fun r X ↦ by
        classical exact hb.infiniteVolumeState_smul hs r X.property } fun X hX ↦ by
    classical
    obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hX
    obtain ⟨φ, h, -, -, hφ⟩ := hb.exists_state_quasiLocal hs
    have h1 := hφ ⟨Y.val, Y.property⟩ ⟨star Y.val, (star Y).property⟩ rfl
    rw [h] at h1
    exact h1

theorem IsLinkBasis.infiniteVolumeFunctional_apply (X : quasiLocalStarAlgebra (IntLink d) κ) :
    hb.infiniteVolumeFunctional hs X = infiniteVolumeState T b o a β X.val :=
  rfl

theorem IsLinkBasis.norm_gnsVector_le (X : quasiLocalStarAlgebra (IntLink d) κ) :
    ‖gnsVector (hb.infiniteVolumeFunctional hs) X‖ ≤ ‖X‖ := by
  classical
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (gnsVector (hb.infiniteVolumeFunctional hs) X)
  have h2 := hb.norm_infiniteVolumeState_le hs (star X * X).property
  rw [inner_gnsVector, hb.infiniteVolumeFunctional_apply hs] at h1
  rw [h1, norm_pow] at h2
  change _ ≤ ‖star X.val * X.val‖ at h2
  rw [CStarRing.norm_star_mul_self, ← sq] at h2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (le_trans ?_ h2)
  simp

/-- **The commutators are symmetric in the vacuum, and defined on a dense set of vectors.** -/
theorem IsLinkBasis.isSymmetricRelation_localCommutators :
    IsSymmetricRelation (hb.infiniteVolumeFunctional hs) (hb.localCommutators d a β) where
  symm p hp q hq := hb.infiniteVolumeState_star_mul_commutator hs hp hq
  dense := by
    set ω := hb.infiniteVolumeFunctional hs
    set S := (fun p : quasiLocalStarAlgebra (IntLink d) κ × quasiLocalStarAlgebra (IntLink d) κ ↦
      gnsVector ω p.1) '' (hb.localCommutators d a β) with hS
    have hcont : Continuous (gnsVector ω) :=
      AddMonoidHomClass.continuous_of_bound (gnsVector ω) 1 fun X ↦ by
        rw [one_mul]
        exact hb.norm_gnsVector_le hs X
    -- the vectors of the local operators
    have h1 : ∀ (B : Finset (IntLink d)) (X : quasiLocalStarAlgebra (IntLink d) κ),
        X.val ∈ (configNet (IntLink d) κ).region B → gnsVector ω X ∈ closure S := by
      refine fun B X hX ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_
      obtain ⟨O, C, hOC, h2⟩ := hb.exists_isLocalCommutator_near hs hX (pow_pos hε 2)
      refine ⟨_, ⟨(⟨O, hOC.left_mem⟩, ⟨C, hOC.right_mem⟩), hOC, rfl⟩, ?_⟩
      rw [dist_eq_norm, ← map_sub]
      set Z := X - (⟨O, hOC.left_mem⟩ : quasiLocalStarAlgebra (IntLink d) κ)
      have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (gnsVector ω Z)
      rw [inner_gnsVector] at h3
      change infiniteVolumeState T b o a β (star (X.val - O) * (X.val - O)) = _ at h3
      rw [h3, norm_pow] at h2
      refine lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt ?_ h2)
      simp
    -- the vectors of the quasi-local operators
    have h2 : ∀ X, gnsVector ω X ∈ closure S := fun X ↦ by
      rw [← closure_closure]
      have h3 : X ∈ closure {Y : quasiLocalStarAlgebra (IntLink d) κ |
          ∃ B, Y.val ∈ (configNet (IntLink d) κ).region B} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have h4 := X.property
        rw [mem_quasiLocalStarAlgebra, ← SetLike.mem_coe, LocalNet.coe_quasiLocal,
          Metric.mem_closure_iff] at h4
        obtain ⟨Y, hY, hXY⟩ := h4 ε hε
        obtain ⟨B, hB⟩ := Set.mem_iUnion.1 hY
        exact ⟨⟨Y, LocalNet.region_le_quasiLocal _ B hB⟩, ⟨B, hB⟩, hXY⟩
      refine map_mem_closure hcont h3 fun Y hY ↦ ?_
      obtain ⟨B, hB⟩ := hY
      exact h1 B Y hB
    have h4 := (denseRange_gnsVector ω).closure_eq
    refine dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ?_)
    rw [← h4]
    exact closure_minimal (Set.range_subset_iff.2 h2) isClosed_closure

/-- **The Hamiltonian of the infinite lattice** on the Hilbert space of the vacuum,
`H O Ω = [H, O] Ω` for the local operators `O` with a bounded commutator. -/
def IsLinkBasis.infiniteVolumeHamiltonian : (hb.infiniteVolumeFunctional hs).GNS →ₗ.[ℂ]
    (hb.infiniteVolumeFunctional hs).GNS :=
  gnsHamiltonian (hb.infiniteVolumeFunctional hs) (hb.localCommutators d a β)

/-- The Hamiltonian of the infinite lattice is densely defined and symmetric. -/
theorem IsLinkBasis.infiniteVolumeHamiltonian_symmetric :
    Dense ((hb.infiniteVolumeHamiltonian hs).domain : Set (hb.infiniteVolumeFunctional hs).GNS) ∧
      (hb.infiniteVolumeHamiltonian hs).IsFormalAdjoint (hb.infiniteVolumeHamiltonian hs) :=
  ⟨(hb.isSymmetricRelation_localCommutators hs).dense_domain,
    (hb.isSymmetricRelation_localCommutators hs).isFormalAdjoint⟩

theorem IsLinkBasis.one_zero_mem_localCommutators : (1, 0) ∈ hb.localCommutators d a β := by
  refine ⟨∅, one_mem _, 0, fun x y ↦ ?_, ?_⟩
  · change (0 : ℂ) = _
    simp
  · change (0 : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ) = _
    simp

/-- **The vacuum has energy zero**: `H Ω = 0`. -/
theorem IsLinkBasis.infiniteVolumeHamiltonian_vacuum :
    ∃ h : gnsVector (hb.infiniteVolumeFunctional hs) 1 ∈ (hb.infiniteVolumeHamiltonian hs).domain,
      hb.infiniteVolumeHamiltonian hs ⟨_, h⟩ = 0 :=
  have h := hb.isSymmetricRelation_localCommutators hs
  ⟨h.mem_domain hb.one_zero_mem_localCommutators,
    (h.apply hb.one_zero_mem_localCommutators).trans (map_zero _)⟩

/-- **The mass gap of the Hamiltonian of the infinite lattice at strong coupling**: for `x` in its
domain, and the vacuum vector `Ω`,

`(4/5) c a (‖x‖² - |⟨Ω, x⟩|²) ≤ ⟨x, H x⟩`. -/
theorem IsLinkBasis.infiniteVolumeHamiltonian_gap (x : (hb.infiniteVolumeHamiltonian hs).domain) :
    4 / 5 * (c * a) * (‖(x : (hb.infiniteVolumeFunctional hs).GNS)‖ ^ 2 -
        ‖⟪gnsVector (hb.infiniteVolumeFunctional hs) 1, x⟫_ℂ‖ ^ 2) ≤
      (⟪(x : (hb.infiniteVolumeFunctional hs).GNS), hb.infiniteVolumeHamiltonian hs x⟫_ℂ).re :=
  (hb.isSymmetricRelation_localCommutators hs).gap_le
    (fun _ hp ↦ hb.infiniteVolumeState_gap hs hp) x

/-- **The vacuum is the only state of energy zero**: `H x = 0` only for the multiples of `Ω`. -/
theorem IsLinkBasis.mem_span_vacuum_of_infiniteVolumeHamiltonian_eq_zero
    (x : (hb.infiniteVolumeHamiltonian hs).domain) (hx : hb.infiniteVolumeHamiltonian hs x = 0) :
    (x : (hb.infiniteVolumeFunctional hs).GNS) ∈
      Submodule.span ℂ {gnsVector (hb.infiniteVolumeFunctional hs) 1} :=
  mem_span_of_gap (norm_gnsVector_one _ (hb.infiniteVolumeState_one hs))
    (mul_pos (by norm_num) (mul_pos hs.gap_pos hs.electric_pos))
    (hb.infiniteVolumeHamiltonian_gap hs x) hx

end YangMills

end LGT

end
