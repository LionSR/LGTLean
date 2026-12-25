/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VacuumState
import LGTLean.Realization.CompactUnitaryLink
import LGTLean.Reduction.ProductVacuum.HeightCutoff

/-!
# The vacuum of a lattice gauge theory with a cutoff of the electric energy

Let `H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)` be the Hamiltonian of a compact matrix
group on a finite lattice, without matter, and let the condition of strong coupling hold for the
couplings `β_p / ρ`, `ρ < 1`. Let `s` be a finite set of states of a link that contains all states
of height `⌈√(E²/C)⌉ ≤ N`, where `C` is a bound of `E²` on the entries of the link variable. The
expectation values of an operator `O` on the links in `A` in the vacuum of `H` and in the ground
vector of the compression of `H` to `s` differ by at most

`4 (√2^{|A|} ‖O‖) e^{|A|/k} ρ^{N+1}`

(`LGT.YangMills.IsLinkBasis.norm_vacuumState_sub_vacuumExpectation_le`). The constant does not depend
on the lattice. The lattice spacing is fixed, and strong coupling is a hypothesis.

*Proof.* A link variable raises the height by at most one, and the statement on a larger finite set
of states is `LGT.ProductVacuum.IsHeightCutoff.norm_vacuumExpectation_sub_le`. The expectation values
on growing sets converge to those of the vacuum.
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

section Cutoff

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Finite V] [Fintype E] (Λ : Lattice V E)
  {κ : Type*} [DecidableEq κ] {b : Module.Basis κ ℂ (Space D)} {f : κ → ℕ}

/-- **A Wilson loop raises the height of a link by at most the number of its visits.** -/
theorem height_le_of_cutoffLoop_ne_zero (h : IsUnitaryLink b f (linkU D) (linkUrev D))
    (s : Finset κ) {x : V} (p : Λ.Path x x) (e : E) {z y : Config fun _ : E ↦ s}
    (hzy : cutoffLoop Λ b s p z y ≠ 0) : f (z e) ≤ f (y e) + p.linkList.count e := by
  have hf := GaugeSystem.isFluxHeight_tensor Λ (fun _ ↦ gaugeLink D) (noMatter V D)
    (noMatterBasis V) (fun _ : E ↦ b) (f := fun _ ↦ f) (fun _ i j ↦ h.raisesBy i j)
    fun _ i j ↦ h.raisesBy_inv i j
  rw [cutoffLoop_apply Λ b s (noMatter V D) (noMatterBasis V) p (fun _ ↦ ())] at hzy
  exact hf.raisesBy_wilsonLoop e p _ _ hzy

/-- The inclusion of a smaller cutoff. -/
def cutoffInclusion (E : Type*) {s₁ s : Finset κ} (hs : s₁ ⊆ s) (_ : E) : s₁ ↪ s :=
  ⟨fun k ↦ ⟨k.val, hs k.property⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun k : s ↦ k.val) h)⟩

variable {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x}

/-- **The Hamiltonian on a smaller cutoff**, which contains all states of height at most `N`. -/
theorem isHeightCutoff_cutoffInteraction (h : IsUnitaryLink b f (linkU D) (linkUrev D)) {o : κ}
    (hfo : f o = 0) (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (ev : κ → ℝ) (a : E → ℝ) (β : P → ℂ)
    {s₁ s : Finset κ} (ho : o ∈ s₁) (hs : s₁ ⊆ s) {N : ℕ} (hN : ∀ k, f k ≤ N → k ∈ s₁) :
    IsHeightCutoff (cutoffInclusion E hs) (fun _ k ↦ f k) N (fun _ : E ↦ (⟨o, hs ho⟩ : s))
      (fun _ : E ↦ (⟨o, ho⟩ : s₁)) (cutoffEnergy s ev a) (cutoffEnergy s₁ ev a)
      (cutoffInteraction Λ b s plaq β) (cutoffInteraction Λ b s₁ plaq β) where
  vacuum := rfl
  energy _ _ := rfl
  term p := by
    have h1 : ∀ {x : V} (q : Λ.Path x x), cutoffLoop Λ b s₁ q =
        (cutoffLoop Λ b s q).submatrix (includeConfig (cutoffInclusion E hs))
          (includeConfig (cutoffInclusion E hs)) := fun q ↦ by
      ext z y
      rw [Matrix.submatrix_apply, cutoffLoop_apply Λ b s (noMatter V D) (noMatterBasis V) q
        (fun _ ↦ ()), cutoffLoop_apply Λ b s₁ (noMatter V D) (noMatterBasis V) q (fun _ ↦ ())]
      rfl
    ext z y
    simp only [cutoffInteraction, h1, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply]
  height_vacuum _ := hfo
  raises p z y hzy e := by
    have hcount : ∀ {x : V} (q : Λ.Path x x), q.linkList.Nodup → q.linkList.count e ≤ 1 :=
      fun q hq ↦ List.nodup_iff_count_le_one.1 hq e
    simp only [cutoffInteraction, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hzy
    by_cases h1 : cutoffLoop Λ b s (plaq p).2 z y = 0
    · rw [h1, mul_zero, zero_add] at hzy
      refine (height_le_of_cutoffLoop_ne_zero Λ h s _ e (right_ne_zero_of_mul hzy)).trans ?_
      refine Nat.add_le_add_left (hcount _ ?_) _
      rw [Lattice.Path.linkList_reverse]
      exact List.nodup_reverse.2 (hplaq p)
    · exact (height_le_of_cutoffLoop_ne_zero Λ h s _ e h1).trans
        (Nat.add_le_add_left (hcount _ (hplaq p)) _)
  exists_eq _ k hk := ⟨⟨k.val, hN _ hk⟩, rfl⟩

end Cutoff

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*} [DecidableEq κ]
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {Λ : Lattice V E} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {Δ v : ℝ} {k d : ℕ}
  {𝔼 : Type*} {η : E ↪ 𝔼} {f : κ → ℕ}

/-- **The vacuum with a cutoff of the electric energy.** Let the finite set `s₁` contain all states
of a link of height at most `N`, for a height that the link variables raise by at most one, and let
the condition of strong coupling hold for the couplings `β_p / ρ`. For an operator `O` on the links
in `A` the expectation value in the vacuum differs from the one in the ground vector at the cutoff
`s₁` (`LGT.YangMills.IsLinkBasis.exists_cutoff_groundVector`) by at most
`4 (√2^{|A|} ‖O‖ e^{|A|/k}) ρ^{N+1}`. The constant does not depend on the lattice. -/
theorem IsLinkBasis.norm_vacuumState_sub_vacuumExpectation_le (hb : IsLinkBasis μ hD hU T b ev o c)
    (hc : 0 < c) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d) {E₀ : ℝ}
    {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω)
    (h : IsUnitaryLink b f (linkU D) (linkUrev D)) (hfo : f o = 0)
    (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (s₁ : LinkCutoff o) {N : ℕ}
    (hN : ∀ k, f k ≤ N → k ∈ s₁.val) {A : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ (configNet 𝔼 κ).region A) :
    ‖vacuumState o η Ω O - vacuumExpectation (fun _ : E ↦ (⟨o, s₁.property⟩ : s₁.val))
        (cutoffEnergy s₁.val ev a) (cutoffInteraction Λ b s₁.val plaq fun p ↦ (ρ : ℂ)⁻¹ * β p)
        (fun _ ↦ (ρ : ℂ)) (compressMatrix (cutConfig η s₁.val ⟨o, s₁.property⟩) O)‖ ≤
      4 * (√2 ^ A.card * ‖O‖ * Real.exp (A.card / k)) * ρ ^ (N + 1) := by
  refine le_of_tendsto ((hb.tendsto_vacuumExpectation hc hρ0 hρ hs hΩ (η := η) O).sub_const _).norm
    ?_
  filter_upwards [eventually_ge_atTop s₁] with s hss
  have hw := (hb.isWeakPerturbationL2 hs hc s.val s.property).isWeakPerturbationIn
  have hw₁ := (hb.isWeakPerturbationL2 hs hc s₁.val s₁.property).isWeakPerturbationIn
  have hcut := isHeightCutoff_cutoffInteraction Λ h hfo hplaq ev a (fun p ↦ (ρ : ℂ)⁻¹ * β p)
    s₁.property hss hN
  have hH : (cutoffInteraction Λ b s.val plaq fun p ↦ (ρ : ℂ)⁻¹ * β p).hamiltonian.IsHermitian := by
    have h1 := isHermitian_cutoffHamiltonian Λ s.val μ hD hU hb.haarInner_eq (fun _ ↦ 0) a plaq
      fun p ↦ (ρ : ℂ)⁻¹ * β p
    have h2 : Matrix.diagonal (fun y : Config fun _ : E ↦ s.val ↦
        (ProductVacuum.energy (cutoffEnergy s.val (fun _ ↦ 0) a) y : ℂ)) = 0 := by
      rw [← Matrix.diagonal_zero]
      congr 1
      funext y
      simp [ProductVacuum.energy]
    rwa [cutoffHamiltonian, h2, zero_add] at h1
  have hsub : (compressMatrix (cutConfig η s.val ⟨o, s.property⟩) O).submatrix
      (includeConfig (cutoffInclusion E hss)) (includeConfig (cutoffInclusion E hss)) =
        compressMatrix (cutConfig η s₁.val ⟨o, s₁.property⟩) O := rfl
  rw [← hsub]
  refine (hcut.norm_vacuumExpectation_sub_le hw hw₁ hH hρ0.le hρ
    (compressMatrix_mem_supportedOperators η s.val _ hO)
    (blockOpNorm_compressMatrix_le η s.val _ hO)
    (hsub ▸ compressMatrix_mem_supportedOperators η s₁.val _ hO)
    (hsub ▸ blockOpNorm_compressMatrix_le η s₁.val _ hO)).trans ?_
  gcongr
  exact card_preimage_le η A

end YangMills

end LGT

end
